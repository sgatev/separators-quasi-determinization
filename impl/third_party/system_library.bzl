"""A repository rule for a C library installed on the system.

It looks for the library under a list of prefixes (Homebrew on macOS, the system
directories on Linux) and links its static archive if there is one, and its
shared library otherwise.
"""

def _system_library_impl(ctx):
    for prefix in ctx.attr.prefixes:
        header = ctx.path(prefix + "/include/" + ctx.attr.header)
        if not header.exists:
            continue
        for libdir in ["lib", "lib/x86_64-linux-gnu", "lib/aarch64-linux-gnu"]:
            for name in ["lib%s.a" % ctx.attr.lib, "lib%s.dylib" % ctx.attr.lib, "lib%s.so" % ctx.attr.lib]:
                library = ctx.path("%s/%s/%s" % (prefix, libdir, name))
                if library.exists:
                    ctx.symlink(prefix + "/include", "include")
                    ctx.symlink(library, name)
                    ctx.file("BUILD.bazel", """\
load("@rules_cc//cc:defs.bzl", "cc_library")

cc_library(
    name = "{name}",
    srcs = ["{library}"],
    hdrs = {hdrs},
    defines = {defines},
    includes = ["include"],
    visibility = ["//visibility:public"],
)
""".format(
                        name = ctx.attr.name.split("+")[-1],
                        library = name,
                        # The headers in the directory of the header, or the
                        # header alone if it lies directly in include/, which
                        # may be /usr/include.
                        hdrs = (
                            'glob(["include/%s/*.h"])' % ctx.attr.header.rpartition("/")[0]
                        ) if "/" in ctx.attr.header else repr(["include/" + ctx.attr.header]),
                        defines = repr(ctx.attr.defines),
                    ))
                    return
    fail("%s not found under %s; install it, e.g. with %s" % (
        ctx.attr.header,
        ctx.attr.prefixes,
        ctx.attr.install_hint,
    ))

system_library = repository_rule(
    implementation = _system_library_impl,
    attrs = {
        "header": attr.string(mandatory = True),
        "lib": attr.string(mandatory = True),
        "prefixes": attr.string_list(mandatory = True),
        "defines": attr.string_list(),
        "install_hint": attr.string(),
    },
    local = True,
)

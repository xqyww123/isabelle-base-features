# bash_process_kill_on_close

Isabelle/ML starts an external program (`Isabelle_System.bash_process`, used by Sledgehammer's
provers, `smt` and many tools) by asking Isabelle/Scala's bash process server, and stops it later by
the uuid the server sends back. An interrupt that arrives before that uuid has been read, in the
first milliseconds, leaves the program running with nobody to stop it: a cancelled or timed-out
Sledgehammer or `smt` call can leave a prover running until it ends by itself, or for ever.

This feature makes the server terminate a process whose client closed the connection before the
result was sent (`src/Pure/System/bash.scala`). Every way a client gives up closes the connection, so
such a process ends within milliseconds. A process that has sent its result is never terminated by
the close that follows, nor is what it left running in the background. For other programs that use
the server: closing the connection before the result means giving up, and the process is
terminated.

## After installing or removing it

The feature changes an Isabelle/Scala source, not the ML sources: no heap is rebuilt, but Isabelle
compiles `lib/classes/isabelle.jar` in its tree anew before the next `isabelle` command that runs
Isabelle/Scala (most do). Make this a step of installing and of removing the package:

```
isabelle scala_build
```

It is required:
- where the users of the Isabelle tree cannot write it, for example a shared installation or an
  image (run it right after the install): until then their `isabelle` commands fail with
  `*** I/O error: <tree>/lib/classes/isabelle.jar`;
- before several Isabelle processes are started at once: each of them would compile;
- for Isabelle-MCP up to 0.7.1, whose launch fails while the jar is stale (fixed in <ISABELLE-MCP VERSION>).

Another package's install script may do the compile inside `conda install`, which then prints
nothing for that time.

## Tests

Build `Kill_On_Close_Test` with `-d tests` using the patched Isabelle.

## Sources

The Isabelle sources a version of this package was made from, with this feature and the ones it is
built on, are a tag of [isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/bash_process_kill_on_close/<m>`, where `<m>` is the last number of the package's
version: version `2026.0.1` was made from `Isabelle2026/bash_process_kill_on_close/1`.

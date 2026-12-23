# try0_interrupt_fix

In Isabelle2026, a thread that runs a proof method of `try0` can stop reacting to interrupts for
good: no cancellation and no timeout reaches it any more. Sledgehammer's tactic provers are try0's
proof methods, so a cancelled Sledgehammer call that goes on with such a prover, for example in the
minimizer, can run for ever.

`Try0_Util.run_tac` (`src/HOL/Tools/try0_util.ML`) takes an interrupt without Isabelle's break flag
(`Exn.Interrupt_Breakdown`) for a stack overflow and returns "no proof". A cancellation can arrive
without its break flag when a thread is interrupted twice in quick succession. When Poly/ML raises an
interrupt it turns the thread's interrupt state `InterruptAsynchOnce` into `InterruptSynch`, and
`run_tac` goes on without restoring it.

This feature makes `run_tac` judge the outcome with interrupts deferred and restore its caller's
interrupt state only as it returns, with `Thread_Attributes.uninterruptible_body`, as
`Isabelle_Thread.try_catch` does: an interrupt that arrives meanwhile reaches the caller. What a
proof method returns is unchanged. Isabelle2025-2's `run_tac` does not catch the interrupt; this
package changes Isabelle2026 only.

## Tests

Build `Try0_Interrupt_Fix_Test` with `-d tests` using the patched Isabelle.

## Sources

The Isabelle sources of a released version are the tag of
[isabelle-patched](https://github.com/xqyww123/isabelle-patched) named
`<Isabelle release>/try0_interrupt_fix/<m>`, where `<m>` is the last number of the package
version. For example, version `2026.0.1` corresponds to `Isabelle2026/try0_interrupt_fix/1`.

theory Try0_Interrupt_Fix_Test
  imports Main
begin

text \<open>
  An interrupt that try0 takes for "no proof" must leave the interrupt state of its
  thread as it was: in state \<^ML>\<open>Thread.Thread.InterruptSynch\<close> neither a
  timeout nor a cancellation reaches the thread any more.
\<close>

text \<open>
  The method interrupts its own thread once, without the break flag that
  \<^ML>\<open>Isabelle_Thread.interrupt_thread\<close> sets, so try0 sees
  \<^ML>\<open>Exn.Interrupt_Breakdown\<close>. It acts only on a subgoal, because
  \<^ML>\<open>Method.method_cmd\<close> also runs it once on a goal without subgoals.
  Without the interrupt it would prove the goal.
\<close>

method_setup interrupt_self = \<open>
  Scan.succeed (K (SIMPLE_METHOD' (SUBGOAL (fn (_, i) =>
    (Thread.Thread.interrupt (Thread.Thread.self ());
     Thread.Thread.testInterrupt ();
     resolve0_tac @{thms TrueI} i)))))\<close>

ML \<open>
local

fun interrupt_state () =
  Thread_Attributes.get_attributes ()
  |> Thread_Attributes.convert_attributes
  |> get_first (fn Thread.Thread.InterruptState s => SOME s | _ => NONE)
  |> the;

val st = Proof.theorem NONE (K I) [[(\<^prop>\<open>True\<close>, [])]] \<^context>;

fun check () =
  let
    (*no interrupt pending, break flag clear*)
    val _ = Isabelle_Thread.expose_interrupt ();
    val state0 = interrupt_state ();
    (*no timeout: Timeout.apply_physical restores the state after this interrupt; it loses
      the state only to an interrupt that arrives as it returns, a moment no test can choose*)
    val result =
      Try0_Util.apply_raw_named_method "interrupt_self" false Try0_Util.no_attrs I NONE
        Try0.empty_facts st;
    val state1 = interrupt_state ();
  in
    if is_some result then error "Method interrupt_self was not interrupted"
    else if state1 <> state0 then
      error ("Try0_Util.apply_raw_named_method took an interrupt for \"no proof\" \
        \and left its thread in interrupt state " ^ \<^make_string> state1 ^
        " instead of " ^ \<^make_string> state0 ^
        ": later timeouts and cancellations do not reach the thread")
    else ()
  end;

in

(*interrupts on, whatever the state of the thread that runs the theory*)
val _ =
  Thread_Attributes.with_attributes Thread_Attributes.private_interrupts
    (fn _ => check ());

end
\<close>

end

theory Test_Lib
  imports Complex_Main
begin

text \<open>Checks for code equations and evaluation, each an error when it fails.\<close>

ML \<open>
structure Test_Lib =
struct

(* code equations *)

(*get_cert rewrites the equations with the simpset of its context*)
fun code_eqns ctxt c =
  let
    val thy = Proof_Context.theory_of ctxt;
    val cert = Code.get_cert (put_simpset HOL_basic_ss ctxt) [] c;
    val (_, eqns) = Code.equations_of_cert thy cert;
  in
    these eqns |> map (fn (_, (SOME thm, _)) => Thm.prop_of (Axclass.overload ctxt thm)
      | _ => error ("No theorem for a code equation of " ^ c))
  end;

fun normal_prop ctxt =
  Thm.cterm_of ctxt #> Local_Defs.meta_rewrite_conv ctxt #> Thm.rhs_of #> Thm.term_of #>
  Logic.varify_global;

(*the registered code equations are exactly the given ones, in this order*)
fun check_eqns ctxt c props =
  let
    val thy = Proof_Context.theory_of ctxt;
    val actual = code_eqns ctxt c;
    val expected = map (normal_prop ctxt) props;
    fun print ts = cat_lines (map (Syntax.string_of_term ctxt) ts);
  in
    if eq_list (Pattern.equiv thy) (actual, expected) then ()
    else error ("Code equations of " ^ c ^ ":\n" ^ print actual ^ "\nexpected:\n" ^ print expected)
  end;

(*the derivation declines the theorems for the given reason*)
fun check_declined ctxt c thms reason =
  (case Conditional_Function_Code.derive (Proof_Context.theory_of ctxt) c thms of
    Conditional_Function_Code.Declined msg =>
      if String.isSubstring reason (Protocol_Message.clean_output msg) then ()
      else error ("Declined for another reason: " ^ msg)
  | Conditional_Function_Code.Derived _ => error ("Not declined: " ^ c));


(* evaluation *)

fun within_limit f x = Timeout.apply (seconds 30.0) f x;

fun check_result ctxt eval t u =
  let val v = within_limit (eval ctxt) t in
    if Envir.aeconv (v, u) then ()
    else error ("Value of " ^ Syntax.string_of_term ctxt t ^ ":\n" ^ Syntax.string_of_term ctxt v)
  end;

fun check_value ctxt = check_result ctxt Code_Evaluation.dynamic_value_strict;
fun check_nbe ctxt = check_result ctxt Nbe.dynamic_value;
fun check_simp ctxt = check_result ctxt Code_Simp.dynamic_value;

(*evaluation fails with a message that contains the given text*)
fun check_failure ctxt text t =
  (case Exn.result (within_limit (Code_Evaluation.dynamic_value_strict ctxt)) t of
    Exn.Res v => error ("No failure: " ^ Syntax.string_of_term ctxt v)
  | Exn.Exn exn =>
      if Exn.is_interrupt exn then Exn.reraise exn
      else if String.isSubstring text (Protocol_Message.clean_output (Runtime.exn_message exn)) then ()
      else error ("Another failure: " ^ Runtime.exn_message exn));

end;
\<close>

end

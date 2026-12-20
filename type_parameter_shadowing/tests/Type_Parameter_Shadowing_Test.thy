theory Type_Parameter_Shadowing_Test
  imports Main
begin

ML \<open>
fun check_parameter thy c sort =
  (case Term.add_tvarsT (Sign.the_const_type thy c) [] of
    [(_, S)] => \<^assert> (S = sort)
  | _ => error ("Expected one type parameter of " ^ quote c));

(*Run each negative case in a fresh state; a different error is not a pass.*)
fun refused thy input expected =
  let
    val commands = Outer_Syntax.parse_text thy (K {theory = thy, skip_theory = false})
      Position.start input;
    fun run [] _ = error ("Unexpected success: " ^ input)
      | run (tr :: rest) st =
          (case Toplevel.command_errors tr st of
            ([], SOME st') => run rest st'
          | (errs, _) =>
              let val msg = cat_lines (map (Protocol_Message.clean_output o #2 o #1) errs)
              in if String.isSubstring expected msg then () else error (input ^ "\n" ^ msg) end);
  in run commands (Toplevel.make_state (SOME (Context.Theory thy))) end;
\<close>

record 'z cell = contents :: 'z

context fixes x :: "'a::order" begin

type_synonym 'a relation = "('a \<times> 'a) set"
type_synonym 'a cell_copy = "\<lparr>contents :: 'a\<rparr>"
type_synonym ('a, 'b) pair_copy = "'a \<times> 'b"

datatype 'a box = Box 'a
datatype ('a::ord) ordered_box = Ordered_Box 'a
datatype 'a wrapper = Wrapper "\<lparr>contents :: 'a\<rparr>"
datatype 'a opt = Absent | Present (get_opt: 'a)
  where "get_opt Absent = (undefined :: 'a)"

lemma "get_opt (Absent :: 'b opt) = (undefined :: 'b)" by (simp add: get_opt_def)

datatype 'a branch = End | More "'a forest"
and 'a forest = Join 'a "'a branch"

codatatype 'a sequence = Next 'a "'a sequence"

ML \<open>
val _ = \<^assert> (\<^typ>\<open>nat relation\<close> = \<^typ>\<open>(nat \<times> nat) set\<close>);
val _ = \<^assert> (\<^typ>\<open>bool cell_copy\<close> = \<^typ>\<open>bool cell\<close>);
val _ = \<^assert> (\<^typ>\<open>(nat, bool) pair_copy\<close> = \<^typ>\<open>nat \<times> bool\<close>);
val _ = List.app (fn c => check_parameter \<^theory> c \<^sort>\<open>type\<close>)
  [\<^const_name>\<open>Box\<close>, \<^const_name>\<open>Wrapper\<close>, \<^const_name>\<open>Present\<close>,
   \<^const_name>\<open>More\<close>, \<^const_name>\<open>Join\<close>, \<^const_name>\<open>Next\<close>];
val _ = check_parameter \<^theory> \<^const_name>\<open>Ordered_Box\<close> \<^sort>\<open>ord\<close>;
val _ = \<^assert> (fastype_of \<^term>\<open>x\<close> = TFree ("'a", \<^sort>\<open>order\<close>));
val _ = \<^assert> (\<^typ>\<open>'a\<close> = fastype_of \<^term>\<open>x\<close>);
\<close>

context fixes y :: "'b::plus" begin

type_synonym ('b, 'a) swap = "'a \<times> 'b"
datatype ('a, 'b) duo = Duo 'a 'b

ML \<open>
val _ = \<^assert> (\<^typ>\<open>(nat, bool) swap\<close> = \<^typ>\<open>bool \<times> nat\<close>);
val _ = \<^assert> (fastype_of \<^term>\<open>Duo True (0::nat)\<close> = \<^typ>\<open>(bool, nat) duo\<close>);
val _ = \<^assert> (fastype_of \<^term>\<open>y\<close> = TFree ("'b", \<^sort>\<open>plus\<close>));
\<close>

end
end

locale holder = fixes x :: "'a::order"
begin

type_synonym 'a items = "'a list"
datatype 'a parcel = Parcel 'a

end

type_synonym (in holder) 'a entries = "'a items"

context holder begin

ML \<open>
val _ = \<^assert> (\<^typ>\<open>nat entries\<close> = \<^typ>\<open>nat list\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Parcel\<close> \<^sort>\<open>type\<close>;
\<close>

end

ML \<open>
val _ = refused \<^theory> "context holder begin type_synonym bad = \"'a list\" end"
  "Extra variables on rhs";
val _ = refused \<^theory> "context holder begin datatype bad = Bad 'a end"
  "Extra type variables on right-hand side";
val _ = refused \<^theory> "context holder begin datatype 'a bad = Bad 'a 'b_ end"
  "Extra type variables on right-hand side";
val _ = refused \<^theory> "context holder begin datatype ('a, 'a) bad = Bad 'a end"
  "Duplicate type parameter";
val _ = refused \<^theory> "context holder begin datatype 'a bad = Bad 'a and 'b bad2 = Bad2 'b end"
  "must have the same type parameters";
val _ = refused \<^theory> "context holder begin datatype ('a::ord) bad = Bad \"'a::plus\" end"
  "Inconsistent sort constraints";
val _ = refused \<^theory>
  "context holder begin datatype 'a bad = A | B (sel: 'a) where \"sel A = x\" end"
  "Type unification failed";
val _ = refused \<^theory> "context holder begin datatype 'a neg = Neg \"'a neg \<Rightarrow> 'a\" end"
  "Inadmissible recursive occurrence";
val _ = refused \<^theory>
  "context holder begin datatype ('a,'b) bad = Stop 'a 'b | Step \"('b,'a) bad\" end"
  "Wrong type arguments in recursive type";
val _ = refused \<^theory> "context holder begin typedecl 'a bad end" "Locally fixed type arguments";
val _ = refused \<^theory> "context holder begin typedef ('a::order) wrap = \"UNIV :: 'a set\""
  "Locally fixed type arguments";
\<close>

end

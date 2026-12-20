theory Type_Parameter_Targets_Test
  imports Type_Parameter_Shadowing_Test
begin

section \<open>Local syntax and explicit binders\<close>

context holder begin

datatype (dead 'a) fixed_arg = Fixed_Arg 'a
datatype (elements: 'a) named_set = Named_Set 'a
datatype 'a decorated ("_ decorated1" [1000] 1000) = Decorated 'a
type_synonym '\<alpha> letters = "'\<alpha> list"

lemma "elements (Named_Set x) = {x}" by simp

ML \<open>
val _ = \<^assert> (\<^typ>\<open>bool decorated1\<close> = \<^typ>\<open>bool decorated\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Fixed_Arg\<close> \<^sort>\<open>type\<close>;
val _ = check_parameter \<^theory> \<^const_name>\<open>Named_Set\<close> \<^sort>\<open>type\<close>;
\<close>

end

context fixes z :: "'\<alpha>::order" and y :: "'b'::plus" and q :: "'a\<^sub>1::order" begin

type_synonym ('\<alpha>, 'b') greek_pair = "'\<alpha> \<times> 'b'"
type_synonym 'a\<^sub>1 letters1 = "'a\<^sub>1 list"
ML \<open>
val _ = \<^assert> (\<^typ>\<open>(nat, bool) greek_pair\<close> = \<^typ>\<open>nat \<times> bool\<close>);
val _ = \<^assert> (\<^typ>\<open>bool letters1\<close> = \<^typ>\<open>bool list\<close>);
\<close>

end

section \<open>Class and instantiation targets\<close>

class has_default = fixes default_value :: 'a
begin

type_synonym 'a class_list = "'a list"
datatype (plugins del: code) 'a class_box = Class_Box 'a

ML \<open>
val _ = \<^assert> (\<^typ>\<open>nat class_list\<close> = \<^typ>\<open>nat list\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Class_Box\<close> [];
\<close>

end

instantiation list :: (has_default) has_default
begin

type_synonym 'a inst_pair = "'a \<times> 'a"
datatype (plugins del: code) 'a inst_box = Inst_Box 'a

ML \<open>
val _ = \<^assert> (\<^typ>\<open>bool inst_pair\<close> = \<^typ>\<open>bool \<times> bool\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Inst_Box\<close> \<^sort>\<open>type\<close>;
\<close>

definition default_value_list :: "'a list" where "default_value_list = []"
instance ..
end

section \<open>Text and checked ML interfaces\<close>

context holder begin

local_setup \<open>fn lthy =>
  let
    fun fixed operation =
      (case Exn.result operation lthy of
        Exn.Res _ => error "A checked ML type was rebound"
      | Exn.Exn exn => \<^assert> (String.isSubstring "Locally fixed type argument"
          (Protocol_Message.clean_output (Runtime.exn_message exn))));
    val T = TFree ("'a", \<^sort>\<open>order\<close>);
    val _ = fixed (Typedecl.abbrev (Binding.name "typed", ["'a"], NoSyn) T);
    fun spec param arg =
      let
        val ty = (([(SOME Binding.empty, param)], Binding.name "packet"), NoSyn);
        val ctr = (((Binding.empty, Binding.name "Packet"), [(Binding.empty, arg)]), NoSyn);
      in (((ty, [ctr]), (Binding.empty, Binding.empty, Binding.empty)), []) end;
    val _ = fixed (BNF_FP_Def_Sugar.co_datatypes BNF_Util.Least_FP BNF_LFP.construct_lfp
      (Ctr_Sugar.default_ctr_options, [spec (T, \<^sort>\<open>order\<close>) T]));
    val (_, lthy') = Typedecl.abbrev_cmd (Binding.name "textual", ["'a"], NoSyn) "'a list" lthy;
  in
    BNF_FP_Def_Sugar.co_datatype_cmd BNF_Util.Least_FP BNF_LFP.construct_lfp
      (Ctr_Sugar.default_ctr_options_cmd, [spec ("'a", NONE) "'a"]) lthy'
  end\<close>

ML \<open>
val _ = check_parameter \<^theory> \<^const_name>\<open>Packet\<close> \<^sort>\<open>type\<close>;
val _ = \<^assert> (\<^typ>\<open>bool textual\<close> = \<^typ>\<open>bool list\<close>);
val _ = \<^assert> (fastype_of \<^term>\<open>x\<close> = TFree ("'a", \<^sort>\<open>order\<close>));
\<close>

end
end

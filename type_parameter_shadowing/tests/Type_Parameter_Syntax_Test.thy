theory Type_Parameter_Syntax_Test
  imports Type_Parameter_Shadowing_Test
begin

section \<open>Type inference during the parsing of a selector default\<close>

consts choose_nat :: nat ("choose0") choose_bool :: bool ("choose0")

context fixes x :: "'a::order" begin

datatype 'a choice_box = Empty_Box | Full_Box (get_choice: "'a \<times> nat")
  where "get_choice Empty_Box = ((undefined :: 'a), choose0)"

lemma "get_choice (Empty_Box :: 'b choice_box) = (undefined, choose_nat)"
  by (simp add: get_choice_def)

end

section \<open>A type identifier without the position wrapper\<close>

context fixes x :: "'a::order" begin

syntax "" :: "tid \<Rightarrow> type" ("RawT _")
type_synonym 'a raw_copy = "RawT 'a"
datatype 'a raw_box = Raw_Box "RawT 'a"

ML \<open>
val _ = \<^assert> (\<^typ>\<open>bool raw_copy\<close> = \<^typ>\<open>bool\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Raw_Box\<close> \<^sort>\<open>type\<close>;
\<close>

end

section \<open>The binder is a parameter even if the same text is a literal in the body\<close>

context fixes x :: 'a begin

type_notation nat ("''a")
type_notation bool ("''b'_")
datatype 'a phantom = Phantom "'a"

ML \<open>
val _ = \<^assert> (domain_type (Sign.the_const_type \<^theory> \<^const_name>\<open>Phantom\<close>) = \<^typ>\<open>nat\<close>);
val _ = check_parameter \<^theory> \<^const_name>\<open>Phantom\<close> \<^sort>\<open>type\<close>;
\<close>

no_type_notation bool ("''b'_")
no_type_notation nat ("''a")

end

section \<open>A free variable introduced by a translation\<close>

syntax "_shadow_beta" :: "type" ("\<beta>")
parse_ast_translation \<open>
  [(\<^syntax_const>\<open>_shadow_beta\<close>,
    K (fn [] => Ast.Variable "'b" | args => raise Ast.AST ("shadow_beta", args)))]
\<close>

ML \<open>
val _ = refused \<^theory> "context holder begin type_synonym 'a bad = \"'a \<times> \<beta>\" end"
  "Extra variables on rhs: \"'b\"";
\<close>

context holder begin

type_synonym ('a, 'b) product_copy = "'a \<times> \<beta>"

ML \<open>
val _ = \<^assert> (\<^typ>\<open>(nat, bool) product_copy\<close> = \<^typ>\<open>nat \<times> bool\<close>);
val ctxt = \<^context>;
val (unchanged, _) = Typedecl.shadow_type_parameters ctxt ["'z"] (fn () => error "body forced");
val _ = \<^assert> (unchanged "'z" = "'z");
val T = TFree ("'b_", \<^sort>\<open>type\<close>);
val encoded = YXML.string_of_body (Term_XML.Encode.typ T);
val term_encoded = YXML.string_of_body
  (Term_XML.Encode.term (Proof_Context.consts_of ctxt) (Free ("v", T)));
val src = Syntax.implode_input \<open>'b_ list\<close>;
val original = Syntax.implode_input \<open>'a\<close>;
val (rename, reading) = Typedecl.shadow_type_parameters ctxt ["'a"] (fn () => [original]);
val candidate = rename "'a";
val _ = \<^assert> (candidate = "'b_");
val (a, raw_sort) = dest_TFree (Syntax.parse_typ (reading ctxt) original);
val _ = \<^assert> (a = rename "'a" andalso a <> "'a");
val _ = \<^assert> (not (null (#1 (Term_Position.decode_positionS raw_sort))));
val _ = \<^assert> (dest_TFree (Syntax.parse_typ ctxt original) = ("'a", raw_sort));
val _ = \<^assert> (Syntax.parse_typ (reading ctxt) "?'a" = Syntax.parse_typ ctxt "?'a");
val outer = TFree ("'a", \<^sort>\<open>order\<close>);
val _ = \<^assert> (Syntax.parse_typ (reading ctxt)
  (YXML.string_of_body (Term_XML.Encode.typ outer)) = outer);

fun check_reserved input =
  let
    val (rename, reading) = Typedecl.shadow_type_parameters ctxt ["'a"] (fn () => [input]);
    val _ = \<^assert> (rename "'a" <> candidate andalso Name.is_internal (rename "'a"));
    val _ = \<^assert> (Syntax.parse_typ (reading ctxt) encoded = T);
    val _ = \<^assert> (fastype_of (Syntax.parse_term (reading ctxt) term_encoded) = T);
  in () end;
val _ = List.app check_reserved ["'b_", "'a'b_", src, encoded, term_encoded];
\<close>

end

end

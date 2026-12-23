theory Kill_On_Close_Test
  imports Main
begin

text \<open>
  The bash-process server terminates a process whose client closes the connection before its
  result, and only such a process.
\<close>

ML \<open>
local

fun marker name = Isabelle_System.create_tmp_path ("kill_on_close_" ^ name) ""

(*send "run" for a script, as Isabelle_System.bash_process does, then run k on the streams*)
fun run_then script k =
  let
    val msg =
     [Bytes.string Bash.server_run,
      Bytes.string script,
      Bytes.empty,
      let open XML.Encode in YXML.bytes_of_body (option string NONE) end,
      let open XML.Encode
      in YXML.bytes_of_body (list (pair string string) [("ISABELLE_TMP", getenv "ISABELLE_TMP")]) end,
      Bytes.string (Value.print_bool false),
      Bytes.string (Value.print_real 0.0),
      Bytes.string "kill_on_close_test"];
    val address = Options.default_string \<^system_option>\<open>bash_process_address\<close>;
    val password = Options.default_string \<^system_option>\<open>bash_process_password\<close>;
  in Socket_IO.with_streams' (fn s => (Byte_Message.write_message (#2 s) msg; k s)) address password end

fun touch_later path = "sleep 2; touch " ^ File.bash_path path

fun check b msg = if b then () else error msg

(*the process would touch its marker 2 s after it started: by then it must be gone*)
fun settle () = Time.sleep (seconds 6.0)

(*slow machines start a process late: wait up to 60 s for a marker that must appear*)
fun appears path =
  let fun poll n = File.exists path orelse (n > 0 andalso (Time.sleep (seconds 0.5); poll (n - 1)))
  in poll 120 end

in

(*a client that closes after reading the uuid, and one that closes before reading anything,
  without sending "kill": their processes are terminated; the first one's uuid check also
  confirms the message for the second*)
val _ =
  let
    val m1 = marker "after_uuid"
    val m2 = marker "before_uuid"
    val _ =
      run_then (touch_later m1) (fn s =>
        check
          (case Byte_Message.read_message_string (#1 s) of
            SOME (head :: _) => head = Bash.server_uuid
          | _ => false)
          "no uuid reply: the server rejected the run message")
    val _ = run_then (touch_later m2) (K ())
    val _ = settle ()
  in
    check (not (File.exists m1)) "closed after the uuid: the process was not terminated";
    check (not (File.exists m2)) "closed before the uuid: the process was not terminated"
  end

(*a process that answered is never killed by the close that follows, nor is what it left
  running in the background*)
val _ =
  let
    val m = marker "background"
    val res =
      Isabelle_System.bash_process
        (Bash.script ("(" ^ touch_later m ^ ") >/dev/null 2>&1 &\necho started"))
  in
    check (Process_Result.out res = "started" andalso Process_Result.ok res) "ordinary call failed";
    check (appears m) "the close after the result killed the background child"
  end

end
\<close>

end

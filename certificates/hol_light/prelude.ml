(* Prelude of a certificate run. Loaded once, after hol.ml, before the certificate lines.

   cert_tm prints a term in a raw form that depends neither on the parser nor on the
   printer: constants and free variables with their types, bound variables as de Bruijn
   indices. The runner compares it with the form HolPy expects, so a statement that HOL
   Light read differently from what was meant is caught.

   cert_run proves one statement and prints one line. A statement counts only if it has no
   hypotheses and the axiom list is still the one printed at the start. *)

#load "unix.cma";;

let rec cert_ty ty =
  if is_vartype ty then "(V " ^ dest_vartype ty ^ ")"
  else let n,args = dest_type ty in
       "(T " ^ n ^ String.concat "" (map (fun a -> " " ^ cert_ty a) args) ^ ")";;

let rec cert_tm bvs tm =
  match tm with
    Var(n,ty) -> (try "(B " ^ string_of_int (index tm bvs) ^ ")"
                  with Failure _ -> "(F " ^ n ^ " " ^ cert_ty ty ^ ")")
  | Const(n,ty) -> "(C " ^ n ^ " " ^ cert_ty ty ^ ")"
  | Comb(f,x) -> "(A " ^ cert_tm bvs f ^ " " ^ cert_tm bvs x ^ ")"
  | Abs(v,b) -> "(L " ^ cert_ty (type_of v) ^ " " ^ cert_tm (v::bvs) b ^ ")";;

exception Cert_timeout;;
let cert_limit = ref 20;;
Sys.set_signal Sys.sigalrm (Sys.Signal_handle (fun _ -> raise Cert_timeout));;

let cert_axioms0 = axioms();;
do_list (fun th -> Printf.printf "CERT-AXIOM %s\n" (cert_tm [] (concl th))) cert_axioms0;;

let cert_run (key:string) (goal:term) (tac:unit->tactic) =
  let t0 = Sys.time() in
  (try
     ignore (Unix.alarm !cert_limit);
     let th = (try prove(goal, tac()) with e -> ignore (Unix.alarm 0); raise e) in
     ignore (Unix.alarm 0);
     if hyp th <> [] then Printf.printf "CERT %s FAIL hypotheses\n" key
     else if axioms() <> cert_axioms0 then Printf.printf "CERT %s FAIL axioms-changed\n" key
     else Printf.printf "CERT %s OK %.3f %s\n" key (Sys.time() -. t0) (cert_tm [] (concl th))
   with e -> Printf.printf "CERT %s FAIL %s\n" key (String.escaped (Printexc.to_string e)));
  flush stdout;;

(* Test the reported observations, not just the fact of uncertainty. *)
Require Import Core Relational Symbolic Safety CallPaths SharedWorlds Feasibility ContractPaths
  ContractCheck StreamBounds Unknown Review9Checks Review11Checks Review12Checks
  Review13Checks Review14Checks.
From Coq Require Import List.
Import ListNotations.

Definition reasons q e :=
  option_map (fun d => (representative d, streamReason d, pathReason d))
    (explainUnknown q e).

Example split_report :
  explainUnknown qm (afterCall splitFive) =
    Some (Report 0 Cut Unproved NoEstimate
      [((Zero, PayloadAt 0 (Literal 0)),true); ((AnswersAt 1,Literal 0),true);
       ((AnswersAt 0,Literal 0),true); ((Pauses,Literal 0),true); ((Zero,Initial),true)]
      (Emit (Scalar (Literal 5)) Hole) (MissingInformation 1) 328).
Proof. vm_compute. reflexivity. Qed.

Example bounds_and_paths :
  reasons q1 (beforeCall splitFive) = Some (0,LowerTooLow,MissingInformation 2) /\
  reasons capOne throughAll = Some (0,UpperTooHigh,MissingInformation 0) /\
  reasons s A = Some (1,NoEstimate,SymbolicFault 0) /\
  reasons s (afterwards (atThree bad)) = Some (0,NoEstimate,SymbolicFault 0) /\
  reasons qm dep2 = Some (0,NoEstimate,MissingInformation 0).
Proof. vm_compute. repeat split. Qed.

(* The bad branch would require n+n = 3. Use the independent proof
   from verify to rule out every legal replay of the reported path. *)
Theorem parity_report_infeasible d :
  explainUnknown s (afterwards (atThree bad)) = Some d ->
  forall n call, legalFor s call ->
    ~ follows (planFor s (afterwards (atThree bad)))
        (playback (answersToQuestions d)) (concrete n call).
Proof.
  intro D. apply (safe_report_infeasible s (examplesFor s) _ d D).
  - refine (verify_open 0 Number s [] (afterwards (atThree bad)) _ [] (Forall2_nil _)).
    vm_compute. reflexivity.
  - rewrite <- (replayObservation _ _ _ _ (diagnosis_valid _ _ _ _ D)).
    eapply covered_report; [reflexivity|exact D].
Qed.

Example definite_no_report :
  explainUnknown qm (afterCall plainFive) = None /\
  explainUnknown s bad = None /\
  explainUnknown (Any,many) (Then Self Inc) = None.
Proof. vm_compute. repeat split. Qed.

(* A particular unsafe body goes from unknown to refuted when we add
   a legal mixed reply. The first report promises only the tested suite. *)
Example diagnostic_suite :
  reasons (Any,many) (guardFirst Self) = Some (0,NoEstimate,MissingInformation 1) /\
  diagnoseWith [unboundedMixed] (guardFirst Self) = None /\
  checkWith [unboundedMixed] (guardFirst Self) = Some false.
Proof. vm_compute. repeat split. Qed.

Example path_labels :
  pathIssueFor (Number, single) 0 End = Some (BelowMinimum 0) /\
  pathIssueFor (Number, single) 0 Pause = None /\
  pathIssueFor (Number, single) 0 (Emit OpaqueTuple Hole) =
    Some (UnexpectedShape 0 OpaqueTuple) /\
  pathIssueFor (Any,optional) 0 (Emit OpaqueTuple (Emit OpaqueTuple Hole)) =
    Some (AboveMaximum 2) /\
  streamIssueFor capOne (Stream Any optional) = Some ShapeTooBroad.
Proof. repeat split. Qed.

Print Assumptions split_report.
Print Assumptions parity_report_infeasible.
Print Assumptions bounds_and_paths.
Print Assumptions definite_no_report.
Print Assumptions diagnostic_suite.
Print Assumptions path_labels.

(* One of the Machine probes. The Coq sequencer demands the addition
   before failure. The paired Machine search can discard a suspension. *)
Require Import MachineProbes.
Example demanded_fault :
  checkContract (Number,optional) (lower (PDiscard tupleInc)) = Some false /\
  explainUnknown (Number,optional) (lower (PDiscard tupleInc)) = None /\
  replayTrace (Number,optional) (lower (PDiscard tupleInc)) = Some Wrong.
Proof. vm_compute. repeat split. Qed.
Print Assumptions demanded_fault.

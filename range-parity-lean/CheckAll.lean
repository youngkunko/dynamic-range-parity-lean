import SignedButterfly
import SignedTail
import ProgramBounds
import Lean.Util.CollectAxioms

/-!
Check all declarations of each imported project module, including private
ones and generated theorem constants. CollectAxioms traverses
types and proof terms in the checked environment. Share one visited set
across roots of the same module so shared dependencies are traversed once.
This checks the trusted basis. Statement matching is a separate audit.
-/
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  for modName in [`RangeParityV6, `SignedBatch, `SignedCaps, `SignedGame, `SignedFinite, `SignedCompare, `SignedEnd, `SignedTail, `SignedButterfly,
      `SignedCorollaries, `Programs, `ProgramBounds] do
    let some i := env.getModuleIdx? modName | throwError "Module is missing: {modName}"
    let data := env.header.moduleData[i]!
    let mut thms := 0
    let mut st : CollectAxioms.State := {}
    for n in data.constNames do
      let some ci := env.checked.get.find? n | throwError "Unknown declaration: {n}"
      match ci with
      | .axiomInfo _ => throwError "Project axiom: {n}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      let (_, next) := ((CollectAxioms.collect n).run env).run st
      st := next
    unless thms > 0 do throwError "No theorems in {modName}"
    for a in st.axioms do
      unless permitted.contains a do throwError "Unapproved axiom {a} in {modName}"
    logInfo m!"PASS {modName} | {data.constNames.size} declarations | {thms} theorem constants including generated proofs | axioms {st.axioms}"

/-! Check the machine-level proof paths. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  for n in [``Audit.main_from_tail, ``Audit.flat_lower_bound,
            ``Audit.flat_tail] do
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    let names := st.visited.toList.filter fun m =>
      (m.toString.splitOn "RangeParity").length > 1
    let required := [``RangeParityQuadratic.finite_quadratic,
      ``RangeParityQuadratic.Greedy.records, ``RangeParityQuadratic.Uniform.frame_records,
      ``RangeParityQuadratic.Cover.frequency_charge, ``RangeParityQuadratic.Paired.pathSign,
      ``RangeParityQuadratic.Paired.mean_project, ``RangeParityQuadratic.Cover.likely_cover,
      ``RangeParityQuadratic.Adaptive.compile_paid, ``RangeParityQuadratic.Publication.encode_spec,
      ``RangeParity.Online.Params.cutQ, ``RangeParity.Online.Params.legalStream,
      ``RangeParity.Online.Params.truthQ, ``RangeParity.Online.Params.changes_disjoint,
      ``RangeParity.Online.recipe_law, ``RangeParity.Online.choose_recipe,
      ``RangeParityQuadratic.Good.merge_paid, ``RangeParityQuadratic.Bridge.Source.compatible,
      ``RangeParityQuadratic.Bridge.weight_bound, ``RangeParityQuadratic.Cancel.cancellation,
      ``RangeParityQuadratic.Butterfly.protocol, ``RangeParityQuadratic.Decoder.correct]
    let specific := if n == ``Audit.flat_lower_bound then
        [``RangeParity.Online.Params.deterministicQ, ``RangeParity.Online.Params.randomQ_points]
      else
        [``RangeParity.Online.Params.deterministic_tail,
         ``RangeParityQuadratic.Adaptive.partial_eval, ``RangeParity.Online.Params.random_tail,
         ``RangeParity.Online.Params.distributionQ]
    let extra := if n == ``Audit.main_from_tail then
        [``Audit.flat_tail, ``Audit.half_tail, ``Audit.returning_spec]
      else if n == ``Audit.flat_tail then
        [``Audit.finish_eq, ``Audit.probability_eq, ``Audit.fetch_and_reply,
         ``RangeParity.Online.Params.tail_chargeQ, ``RangeParity.Online.Params.tail_exteriorQ,
         ``RangeParity.Online.Params.invalid_tail, ``RangeParity.Online.Params.tail_good_answer,
         ``RangeParity.Online.Params.compareTail]
      else [``Audit.queryMean, ``Audit.query_eq]
    logInfo m!"{n}   axioms={st.axioms}, project references={names.length}"
    unless st.axioms.size == 3 && st.axioms.contains ``Classical.choice &&
        st.axioms.contains ``propext && st.axioms.contains ``Quot.sound do
      throwError "Unexpected axiom set for {n}"
    let common := [``Audit.flatLaw,``Audit.cost_eq,``Audit.parity_eq,``Audit.stopped_eq,
      ``RangeParityQuadratic.Overflow.overflow_bits, ``RangeParityQuadratic.Cancel.magnitude,
      ``RangeParityQuadratic.Cancel.tail_bound, ``RangeParityQuadratic.Frame.recombine,
      ``RangeParityQuadratic.Numeric.loss, ``RangeParityQuadratic.Numeric.pack,
      ``RangeParityQuadratic.Good.target_mass, ``RangeParityQuadratic.compare,
      ``RangeParityQuadratic.scale]
    for d in required ++ specific ++ extra ++ common do
      unless st.visited.contains d do
        throwError "Missing dependency {d} in {n}"
      logInfo m!"PASS {d}"

#check Audit.flat_lower_bound
#check Audit.flat_tail
#check RangeParityQuadratic.PaperButterfly.moment
#check RangeParityQuadratic.PaperButterfly.butterfly
#check RangeParityQuadratic.ManuscriptChecks.cover_simulation
#check RangeParity.Online.recipe_unique

#check Audit.main_from_tail
#check Audit.nonvacuous
#check RangeParityQuadratic.Greedy.reconstruct_flags
#check RangeParityQuadratic.Overflow.overflow_bits
#check RangeParityQuadratic.Cancel.cancellation
#check RangeParityQuadratic.ManuscriptChecks.weight_unconditional
#check RangeParityQuadratic.ManuscriptChecks.simulation_corollary

/-! Verify the proofs linking the new endpoints to the original ones. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let arrays := [``SelectionLB.order_statistics, ``SelectionLB.rank_correct,
    ``SelectionLB.rescale, ``SelectionLB.warm, ``SelectionLB.columns,
    ``SelectionLB.initial_history, ``SelectionLB.bounds, ``Audit.flat_lower_bound]
  let full := [``SelectionLB.index_lower_bound, ``SelectionLB.parity_guarantee,
    ``SelectionLB.indexBit_eval] ++ arrays
  let roots := [
    (``ButterflyLB.path_tail, [``Audit.flat_tail, ``ButterflyLB.recover_stream,
      ``ButterflyLB.ask_injective, ``ButterflyLB.answer_eq, ``ButterflyLB.reply_eq,
      ``ButterflyLB.update_eq, ``ButterflyLB.probability_eq, ``ButterflyLB.recipe_size]),
    (``ButterflyLB.path_main, [``ButterflyLB.path_tail, ``ButterflyLB.legal_updates,
      ``ButterflyLB.probes_eq, ``Audit.half_tail]),
    (``StabbingLB.stabbing, [``Audit.main_from_tail, ``StabbingLB.parity_map,
      ``StabbingLB.probes_eq, ``StabbingLB.updates_eq]),
    (``SelectionLB.prefix_selection, arrays), (``SelectionLB.range_median, arrays),
    (``SelectionLB.prefix_selection_index, full), (``SelectionLB.range_median_index, full)]
  for (n, required) in roots do
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    for d in required do
      unless st.visited.contains d do
        throwError "Missing dependency {d} in {n}"
    logInfo m!"PASS endpoint {n} | {required.length} checked dependencies | {st.axioms}"

#check ButterflyLB.path_tail
#check ButterflyLB.path_main
#check StabbingLB.stabbing
#check SelectionLB.prefix_selection
#check SelectionLB.range_median
#check SelectionLB.prefix_selection_index
#check SelectionLB.range_median_index


/-! Check that the new results actually use signed batching and the cap decoder. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let common := [``RangeParityQuadratic.SignedBatch.row,
     ``RangeParityQuadratic.SignedBatch.aggregate, ``RangeParityQuadratic.SignedCaps.target_eq,
     ``RangeParityQuadratic.SignedCaps.compressed_public, ``RangeParityQuadratic.Butterfly.protocolAbs,
     ``RangeParityQuadratic.signedFinite, ``RangeParity.Online.Params.signedCompareQ,
     ``RangeParityQuadratic.Uniform.frame_records, ``RangeParityQuadratic.Cancel.cancellation]
  for n in [``Audit.flat_bounded_error, ``Audit.flat_third_tail,
            ``ButterflyLB.path_bounded_error, ``ButterflyLB.path_bounded_error_real] do
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    let extra := if n == ``Audit.flat_third_tail then
      [``RangeParity.Online.Params.deterministic_signed_tail, ``Audit.signed_tail_transfer]
    else [``RangeParity.Online.Params.signedAdvantage, ``Audit.successMean]
    for d in common ++ extra do
      unless st.visited.contains d do throwError "Missing dependency {d} in {n}"
    for d in [``RangeParityQuadratic.finite_quadratic, ``Audit.flat_tail, ``Audit.flat_lower_bound] do
      if st.visited.contains d then throwError "Unexpected exact-case dependency {d} in {n}"
    logInfo m!"PASS signed endpoint {n} | {st.axioms}"

#check Audit.flat_bounded_error
#check Audit.flat_third_tail
#check ButterflyLB.path_bounded_error_real

/-! Corollary 1.3 with bounded error and the bounds for arbitrary programs. Each
must use the bounded-error bound for range parity and avoid the exact one. -/
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let rank := [``SelectionLB.bounds_of_error, ``SelectionLB.initial_history_of_work,
    ``SelectionLB.rank_correct, ``Audit.flat_bounded_error]
  let programs := [``CellProbe.Program.compile_run, ``CellProbe.Statistics.tree_work,
    ``CellProbe.avg_integral]
  for (n, required) in [
      (``StabbingLB.stabbing_bounded_error, [``Audit.flat_bounded_error, ``StabbingLB.parity_map]),
      (``SelectionLB.prefix_selection_bounded_error, rank),
      (``SelectionLB.range_median_bounded_error, rank),
      (``SelectionLB.prefix_selection_index_bounded_error, rank),
      (``SelectionLB.range_median_index_bounded_error, rank),
      (``CellProbe.range_parity, ``Audit.flat_bounded_error :: programs),
      (``CellProbe.range_parity_every_input, ``CellProbe.range_parity :: programs),
      (``CellProbe.range_parity_tail, ``Audit.flat_third_tail ::
        ``CellProbe.Program.compile_reads :: ``CellProbe.Program.compile_cut :: programs),
      (``CellProbe.path_parity, ``ButterflyLB.path_bounded_error_real :: programs),
      (``CellProbe.stabbing, ``StabbingLB.stabbing_bounded_error :: programs),
      (``CellProbe.stabbing_every_input, ``CellProbe.stabbing :: programs),
      (``CellProbe.prefix_selection, ``CellProbe.Program.compile_run :: rank),
      (``CellProbe.range_median, ``CellProbe.Program.compile_run :: rank)] do
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    for ax in st.axioms do
      unless permitted.contains ax do throwError "Unapproved axiom {ax} in {n}"
    for d in required do
      unless st.visited.contains d do throwError "Missing dependency {d} in {n}"
    for d in [``RangeParityQuadratic.finite_quadratic, ``Audit.flat_tail, ``Audit.flat_lower_bound] do
      if st.visited.contains d then throwError "Unexpected exact-case dependency {d} in {n}"
    logInfo m!"PASS program endpoint {n} | {st.axioms}"

#check StabbingLB.stabbing_bounded_error
#check SelectionLB.prefix_selection_bounded_error
#check SelectionLB.range_median_bounded_error
#check CellProbe.range_parity
#check CellProbe.range_parity_every_input
#check CellProbe.path_parity
#check CellProbe.stabbing_every_input
#check CellProbe.prefix_selection
#check CellProbe.range_median

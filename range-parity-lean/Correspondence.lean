import RangeParityV6
import Lean.Util.CollectAxioms

/- Report the types that underlie the manuscript comparison.
   No new proof declarations or additional assumptions are introduced. -/

-- Main bounds and the hard distribution
#check ButterflyLB.path_main
#check ButterflyLB.path_tail
#print ButterflyLB.SizeBounds
#print RangeParity.Online.Recipe
#check RangeParity.Online.choose_recipe
#print RangeParity.Online.polyWidth
#print RangeParity.WindowCost.side
#print RangeParity.WindowCost.stop
#print RangeParity.Online.Params.B
#print RangeParity.Online.Params.L
#print RangeParity.Online.Params.levels
#print RangeParity.Online.Params.half
#print RangeParity.Online.Params.depth
#print RangeParity.Online.Params.tailLen
#print RangeParity.Online.Params.scale
#print RangeParity.Online.Params.capQ
#print RangeParity.Online.Params.cutoffQ
#print RangeParity.Online.Params.allowance
#check RangeParity.Online.Params.apart
#check RangeParity.Online.Params.cutQ
#check RangeParity.Online.Params.tail_chargeQ
#check RangeParity.Online.Params.tail_exteriorQ
#check RangeParity.Online.Params.tail_good_answer
#check RangeParity.Online.Params.compareTail
#check RangeParity.Online.Params.deterministic_tail
#check RangeParity.Online.Params.distributionQ
#print Audit.countReads
#print Audit.flatLaw
#check Audit.fetch_and_reply
#check Audit.flat_tail
#check Audit.half_tail
#check Audit.main_from_tail
#check Audit.flat_lower_bound

-- The one-way bound and its disjointness indicator
open RangeParityQuadratic
#print PaperButterfly.disjoint
#print PaperButterfly.payoff
#check PaperButterfly.moment
#check PaperButterfly.protocol
#check PaperButterfly.butterfly
#check Butterfly.protocol

-- Cover, cancellation, weight, simulation
#check Cover.likely_cover
#check Cover.frequency_charge
#check Greedy.records
#check Greedy.reconstruct_flags
#check Uniform.frame_records
#check Overflow.overflow_bits
#check Numeric.pack
#check Numeric.loss
#check Cancel.cancellation
#check Cancel.tail_bound
#check Bridge.coupled
#check Bridge.weight_bound
#check ManuscriptChecks.weight_unconditional
#check ManuscriptChecks.simulation_corollary
#check ManuscriptChecks.cover_simulation
#check ManuscriptChecks.packed_decoder

-- Appendix A
#print RangeParity.RankCompression.Matches
#check RangeParity.RankCompression.compressed_dominance
#check ButterflyLB.answer_snoc
#check ButterflyLB.legal_updates
#check ButterflyLB.ask_injective
#check ButterflyLB.recover_stream
#check ButterflyLB.decode_prefix
#check ButterflyLB.reply_eq
#check ButterflyLB.probability_eq
#check ButterflyLB.update_eq
#check ButterflyLB.probes_eq
#check StabbingLB.stabbing
#print SelectionLB.Guarantee
#print SelectionLB.IndexGuarantee
#print SelectionLB.Valid
#print SelectionLB.Legal
#print SelectionLB.IsRank
#print SelectionLB.LowerBound
#check SelectionLB.rank_correct
#check SelectionLB.warm
#check SelectionLB.initial_history
#check SelectionLB.rescale
#check SelectionLB.columns
#check SelectionLB.bounds
#check SelectionLB.order_statistics
#check SelectionLB.prefix_selection
#check SelectionLB.prefix_selection_index
#check SelectionLB.range_median
#check SelectionLB.range_median_index

-- Distinguish the core proof path from separate paper-facing lemmas.
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let roots := [``Audit.flat_tail, ``Audit.main_from_tail, ``Audit.flat_lower_bound,
    ``ButterflyLB.path_tail, ``ButterflyLB.path_main, ``StabbingLB.stabbing,
    ``SelectionLB.prefix_selection, ``SelectionLB.range_median,
    ``SelectionLB.prefix_selection_index, ``SelectionLB.range_median_index]
  let nodes := [``Butterfly.protocol, ``PaperButterfly.butterfly, ``Cover.likely_cover,
    ``Greedy.records, ``Overflow.overflow_bits, ``Cover.frequency_charge,
    ``Cancel.cancellation, ``Bridge.coupled, ``Bridge.weight_bound,
    ``ManuscriptChecks.weight_unconditional, ``ManuscriptChecks.simulation_corollary,
    ``ManuscriptChecks.cover_simulation, ``RangeParity.RankCompression.compressed_dominance,
    ``RangeParity.Online.Params.deterministic_tail, ``RangeParity.Online.Params.compareTail,
    ``ButterflyLB.recover_stream, ``ButterflyLB.ask_injective, ``SelectionLB.rank_correct,
    ``SelectionLB.warm, ``SelectionLB.index_lower_bound] ++ roots
  for n in roots do
    let (_, st) := ((CollectAxioms.collect n).run env).run {}
    let found := nodes.filter (fun x => x != n && st.visited.contains x)
    logInfo m!"Reachable from {n} among the selected names | {found}"
    if n == ``Audit.flat_tail && st.visited.contains ``ButterflyLB.path_tail then
      throwError "Unexpected reverse dependency"
    for d in [``Butterfly.protocol, ``Cancel.cancellation, ``Bridge.weight_bound, ``Cover.likely_cover] do
      unless st.visited.contains d do throwError "Missing core dependency {d} for {n}"
  logInfo "PASS gates for ten endpoints"

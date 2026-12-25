import Erdos128

/- Spec -/
#check Erdos128.Erdos128Conjecture
#check Erdos128.Erdos128RationalBound
#check Erdos128.SparseHalfBound
#check Erdos128.Erdos128At
#check Erdos128.blowupC5

/- GraphSums -/
#check Erdos128.arc
#check Erdos128.edges

#check Erdos128.arc_symm
#print axioms Erdos128.arc_symm
#check Erdos128.arc_self
#print axioms Erdos128.arc_self
#check Erdos128.arc_nonneg
#print axioms Erdos128.arc_nonneg
#check Erdos128.deg_card
#print axioms Erdos128.deg_card
#check Erdos128.near_indep
#print axioms Erdos128.near_indep
#check Erdos128.sum_near
#print axioms Erdos128.sum_near
#check Erdos128.arc_sum
#print axioms Erdos128.arc_sum
#check Erdos128.edges_eq
#print axioms Erdos128.edges_eq
#check Erdos128.edges_univ
#print axioms Erdos128.edges_univ
#check Erdos128.indep_edges
#print axioms Erdos128.indep_edges

/- Basic -/
#check Erdos128.FractionalGood
#check Erdos128.Good
#check Erdos128.cost
#check Erdos128.blowup
#check Erdos128.fiberMean

#check Erdos128.rational_iff
#print axioms Erdos128.rational_iff
#check Erdos128.conjecture_iff
#print axioms Erdos128.conjecture_iff
#check Erdos128.half_iff
#print axioms Erdos128.half_iff
#check Erdos128.Good.witness
#print axioms Erdos128.Good.witness
#check Erdos128.mass_mark
#print axioms Erdos128.mass_mark
#check Erdos128.mark_box
#print axioms Erdos128.mark_box
#check Erdos128.pair_symm
#print axioms Erdos128.pair_symm
#check Erdos128.pair_add
#print axioms Erdos128.pair_add
#check Erdos128.pair_scale
#print axioms Erdos128.pair_scale
#check Erdos128.cost_scale
#print axioms Erdos128.cost_scale
#check Erdos128.cost_add
#print axioms Erdos128.cost_add
#check Erdos128.pair_mark
#print axioms Erdos128.pair_mark
#check Erdos128.cost_mark
#print axioms Erdos128.cost_mark
#check Erdos128.cost_mono
#print axioms Erdos128.cost_mono
#check Erdos128.cost_nonneg
#print axioms Erdos128.cost_nonneg
#check Erdos128.pair_bump
#print axioms Erdos128.pair_bump
#check Erdos128.cost_bump
#print axioms Erdos128.cost_bump
#check Erdos128.cost_shift
#print axioms Erdos128.cost_shift
#check Erdos128.compress_step
#print axioms Erdos128.compress_step
#check Erdos128.compress
#print axioms Erdos128.compress
#check Erdos128.round_down
#print axioms Erdos128.round_down
#check Erdos128.round_half
#print axioms Erdos128.round_half
#check Erdos128.good_of_fractional
#print axioms Erdos128.good_of_fractional
#check Erdos128.pullback_free
#print axioms Erdos128.pullback_free
#check Erdos128.blowup_free
#print axioms Erdos128.blowup_free
#check Erdos128.blowup_cost
#print axioms Erdos128.blowup_cost
#check Erdos128.blowup_mean
#print axioms Erdos128.blowup_mean
#check Erdos128.blowup_lift
#print axioms Erdos128.blowup_lift
#check Erdos128.blowup_round
#print axioms Erdos128.blowup_round
#check Erdos128.blowup_transfer_gap
#print axioms Erdos128.blowup_transfer_gap
#check Erdos128.blowup_transfer
#print axioms Erdos128.blowup_transfer
#check Erdos128.sparseHalfBound_transfer
#print axioms Erdos128.sparseHalfBound_transfer
#check Erdos128.FractionalGood.good
#print axioms Erdos128.FractionalGood.good
#check Erdos128.fractional_blowup_iff
#print axioms Erdos128.fractional_blowup_iff
#check Erdos128.sparseHalfBound_iff_fractional
#print axioms Erdos128.sparseHalfBound_iff_fractional

/- Tightness -/
#check Erdos128.LeastAt
#check Erdos128.Tight
#check Erdos128.cycle5
#check Erdos128.petersenGraph
#check Erdos128.blowupPetersen

#check Erdos128.cycle5_free
#print axioms Erdos128.cycle5_free
#check Erdos128.blowupC5_eq
#print axioms Erdos128.blowupC5_eq
#check Erdos128.blowupC5_free
#print axioms Erdos128.blowupC5_free
#check Erdos128.cycle5_cost
#print axioms Erdos128.cycle5_cost
#check Erdos128.cycle5_lower
#print axioms Erdos128.cycle5_lower
#check Erdos128.blowupC5_exact
#print axioms Erdos128.blowupC5_exact
#check Erdos128.petersenGraph_free
#print axioms Erdos128.petersenGraph_free
#check Erdos128.blowupPetersen_free
#print axioms Erdos128.blowupPetersen_free
#check Erdos128.petersen_cost
#print axioms Erdos128.petersen_cost
#check Erdos128.petersen_five
#print axioms Erdos128.petersen_five
#check Erdos128.blowupPetersen_exact
#print axioms Erdos128.blowupPetersen_exact
#check Erdos128.blowupC5_tight
#print axioms Erdos128.blowupC5_tight
#check Erdos128.blowupPetersen_tight
#print axioms Erdos128.blowupPetersen_tight
#check Erdos128.sparseHalf_constant_necessary
#print axioms Erdos128.sparseHalf_constant_necessary

/- LowDensity -/
#check Erdos128.Low.Admissible
#check Erdos128.Low.quartic

#check Erdos128.Low.quartic_admissible
#print axioms Erdos128.Low.quartic_admissible
#check Erdos128.Low.of_admissible
#print axioms Erdos128.Low.of_admissible
#check Erdos128.low_density_param
#print axioms Erdos128.low_density_param
#check Erdos128.low_density_42
#print axioms Erdos128.low_density_42
#check Erdos128.low_density_43
#print axioms Erdos128.low_density_43
#check Erdos128.low_density_23_1000
#print axioms Erdos128.low_density_23_1000
#check Erdos128.low_density_44
#print axioms Erdos128.low_density_44
#check Erdos128.low_density_45
#print axioms Erdos128.low_density_45
#check Erdos128.low_density_50
#print axioms Erdos128.low_density_50
#check Erdos128.low_density_23_250
#print axioms Erdos128.low_density_23_250
#check Erdos128.low_density_exact_50
#print axioms Erdos128.low_density_exact_50

/- HighDensityIndep -/
#check Erdos128.expansionBound

#check Erdos128.heavy_independent
#print axioms Erdos128.heavy_independent
#check Erdos128.independent_expansion
#print axioms Erdos128.independent_expansion
#check Erdos128.expansionBound_large
#print axioms Erdos128.expansionBound_large
#check Erdos128.expansionBound_small
#print axioms Erdos128.expansionBound_small
#check Erdos128.good_of_indepNum
#print axioms Erdos128.good_of_indepNum
#check Erdos128.maxDegree_le_indepNum
#print axioms Erdos128.maxDegree_le_indepNum
#check Erdos128.good_of_maxDegree
#print axioms Erdos128.good_of_maxDegree
#check Erdos128.high_density
#print axioms Erdos128.high_density
#check Erdos128.indep_degree_reduction
#print axioms Erdos128.indep_degree_reduction
#check Erdos128.high_density_param
#print axioms Erdos128.high_density_param
#check Erdos128.high_density_42
#print axioms Erdos128.high_density_42
#check Erdos128.reduction_42
#print axioms Erdos128.reduction_42
#check Erdos128.high_density_43
#print axioms Erdos128.high_density_43
#check Erdos128.reduction_43
#print axioms Erdos128.reduction_43
#check Erdos128.high_density_23_1000
#print axioms Erdos128.high_density_23_1000
#check Erdos128.reduction_23_1000
#print axioms Erdos128.reduction_23_1000
#check Erdos128.high_density_44
#print axioms Erdos128.high_density_44
#check Erdos128.reduction_44
#print axioms Erdos128.reduction_44
#check Erdos128.high_density_45
#print axioms Erdos128.high_density_45
#check Erdos128.reduction_45
#print axioms Erdos128.reduction_45
#check Erdos128.high_density_50
#print axioms Erdos128.high_density_50
#check Erdos128.reduction_50
#print axioms Erdos128.reduction_50

/- HighDensityExact -/
#check Erdos128.high_density_exact_50
#print axioms Erdos128.high_density_exact_50
#check Erdos128.high_density_exact_50_raw
#print axioms Erdos128.high_density_exact_50_raw
#check Erdos128.exact_density_regimes
#print axioms Erdos128.exact_density_regimes

/- Erdos128 -/
#check Erdos128.MiddleBound
#check Erdos128.MiddleBound50Strict

#check Erdos128.sparseHalfBound_of_middle
#print axioms Erdos128.sparseHalfBound_of_middle
#check Erdos128.middle_42
#print axioms Erdos128.middle_42
#check Erdos128.middle_43
#print axioms Erdos128.middle_43
#check Erdos128.middle_23_1000
#print axioms Erdos128.middle_23_1000
#check Erdos128.middle_44
#print axioms Erdos128.middle_44
#check Erdos128.middle_45
#print axioms Erdos128.middle_45
#check Erdos128.middle_50
#print axioms Erdos128.middle_50
#check Erdos128.middle_50_strict
#print axioms Erdos128.middle_50_strict

/- Monotonicity, all fourteen closed bands, their assembly and graph interfaces. -/
#check Erdos128.Good.mono
#print axioms Erdos128.Good.mono
#check Erdos128.SparseHalfBound.mono
#print axioms Erdos128.SparseHalfBound.mono
#check Erdos128.middle_5_211
#print axioms Erdos128.middle_5_211
#check Erdos128.slice_221
#print axioms Erdos128.slice_221
#check Erdos128.slice_270
#print axioms Erdos128.slice_270
#check Erdos128.slice_285
#print axioms Erdos128.slice_285
#check Erdos128.slice_292
#print axioms Erdos128.slice_292
#check Erdos128.slice_297
#print axioms Erdos128.slice_297
#check Erdos128.slice_301
#print axioms Erdos128.slice_301
#check Erdos128.slice_305
#print axioms Erdos128.slice_305
#check Erdos128.slice_310
#print axioms Erdos128.slice_310
#check Erdos128.slice_315
#print axioms Erdos128.slice_315
#check Erdos128.slice_322
#print axioms Erdos128.slice_322
#check Erdos128.slice_330
#print axioms Erdos128.slice_330
#check Erdos128.slice_340
#print axioms Erdos128.slice_340
#check Erdos128.slice_352
#print axioms Erdos128.slice_352
#check Erdos128.slice_370
#print axioms Erdos128.slice_370
#check Erdos128.middle_bound_5_211
#print axioms Erdos128.middle_bound_5_211
#check Erdos128.bound_5_211
#print axioms Erdos128.bound_5_211
#check Erdos128.erdos_128_constant_5_211
#print axioms Erdos128.erdos_128_constant_5_211
#check Erdos128.middle_bound_42
#print axioms Erdos128.middle_bound_42
#check Erdos128.bound_42
#print axioms Erdos128.bound_42
#check Erdos128.erdos_128_constant_42
#print axioms Erdos128.erdos_128_constant_42
#check Erdos128.Cert.classify_comap
#print axioms Erdos128.Cert.classify_comap
#check Erdos128.Cert.rep8_free
#print axioms Erdos128.Cert.rep8_free
#check Erdos128.Cert.average
#print axioms Erdos128.Cert.average

/- Changing only the numerator must invalidate this column of the 297 slice. -/
open Erdos128.Cert in
example : inspect c297 1 211 297 301 entries0_0 entries0_2 entries0_4 entries0_6 = false := by
  decide +kernel

/- Select by defining module so private and generated auxiliary theorems
   are checked as well, even outside the dependency closure of bound_5_211. -/
open Lean in
run_cmd do
  let hdr := (← getEnv).header
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : Nat := 0
  for mod in hdr.moduleNames, data in hdr.moduleData do
    if Name.isPrefixOf `Erdos128 mod then
      modules := modules + 1
      for decl in data.constants do
        if let .thmInfo t := decl then
          for dep in ← collectAxioms t.name do
            unless allowed.contains dep do
              throwError "{mod}: {t.name} depends on {dep}"
          count := count + 1
  if count == 0 then throwError "No project theorems found"
  logInfo m!"Checked dependencies of {count} theorem declarations in {modules} Erdos128 modules."

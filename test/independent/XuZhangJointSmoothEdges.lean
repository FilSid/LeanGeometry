import LeanGeometry.Bridges.Kahler.ShrinkerFanoRigidity
import Lean
import Mathlib.Util.AssertNoSorry

open Lean Lean.Elab.Command
open LeanGeometry.Kahler.IsKahlerRicciShrinker
assert_no_sorry exists_product_via_regular_fibers
assert_no_sorry compactSpace_via_regular_fibers
assert_no_sorry exists_aligned_joint_projection
assert_no_sorry exists_joint_projection
assert_no_sorry exists_kahler_einstein_product
assert_no_sorry isRigid_of_constant_scalar
assert_no_sorry isRigid_iff_exists_fano_kahler_einstein_product
assert_no_sorry exists_rigid_product_with_potential

-- Follow project constants through compiled declarations, including private bodies.
private def checkLocal (start : Name) (need avoid : List Name) : CommandElabM Unit := do
  let env ← getEnv
  let mut todo := #[start]
  let mut seen : NameSet := {}
  let mut i := 0
  while h : i < todo.size do
    let name := todo[i]
    i := i + 1
    if seen.contains name then continue
    seen := seen.insert name
    let some decl := env.checked.get.find? name | throwError "cannot read {name}"
    for x in decl.getUsedConstantsAsSet do
      if seen.contains x then continue
      let some idx := env.getModuleIdxFor? x | continue
      let modname := env.header.moduleNames[idx.toNat]!
      if (`LeanGeometry).isPrefixOf modname then
        todo := todo.push x
  for x in need do
    unless seen.contains x do throwError "{start} missing {x}"
  for x in avoid do
    if seen.contains x then throwError "{start} unexpectedly uses {x}"
  logInfo m!"{start} reaches {seen.toList.length} local declarations. Required {need}. Absent {avoid}."

set_option maxHeartbeats 5000000 in
run_cmd do
  let s := (`LeanGeometry.Kahler.IsKahlerRicciShrinker ++ ·)
  let g := (`LeanGeometry.Kahler ++ ·)
  let p := (`LeanGeometry.Kahler.IsPositiveForm ++ ·)
  let prep := s `exists_trivialized_homogeneous_submersion
  let front := s `exists_direct_image_of_trivialized_submersion
  let use := s `exists_aligned_product_of_trivialized_submersion
  let tail := s `exists_aligned_product_of_radial_density
  let product := s `exists_product_via_regular_fibers
  let flow := s `exists_gradient_flow_of_constant_scalar
  let externalOnly := [prep, s `exists_smooth_projection, s `exists_ae_projection,
    s `exists_proper_coordinates_of_limit, s `exists_parallel_frame_of_limit,
    s `exists_zero_fiber_product, s `simplyConnectedSpace]
  let afterLeaf := [p `exists_parallel_frame_of_holomorphic_submersion,
    s `exists_product_of_parallel_submersion, p `exists_ordered_translations]
  checkLocal front [p `exists_normalized_submersion, s `exists_density_of_trivialization,
    g `exists_directImage_of_compact_trivialization, g `concaveOn_logDiagonalFlowDensity,
    p `hasConcaveProjectionDensities_of_diagonalFlow, s `exists_radial_limit_of_normalized_submersion,
    g `measure_eq_and_ae_frame_of_section, p `exists_volume_saturation,
    s `chartRealCovDeriv_eq_projection_of_limit, p `exists_flat_leaf_of_gradient_dilations]
    (externalOnly ++ afterLeaf)
  checkLocal use ([front, tail, s `measure_eq_of_radial_limit,
    s `fiber_volume_eq_of_radial_limit, s `regular_geometry_with_frame_of_radial_limit] ++ afterLeaf)
    externalOnly
  checkLocal prep (externalOnly.tail ++ [p `exists_ordered_translations]) [front, use, product]
  checkLocal (s `compactSpace_via_regular_fibers) [product, prep, use] [s `compactSpace_of_ricci_pos]
  checkLocal (s `isRigid_of_constant_scalar) [product, prep, use, flow, g `einstein_of_constant_scalar] []

import LeanGeometry
import Lean

/-! Run with `lake env lean -DwarningAsError=true test/independent/IlmanenFlowAxioms.lean`.
Check the flow results individually, then inspect the entire imported Ilmanen
library, including the geometric prerequisites and private declarations. -/

#print axioms LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_radon_weakStaticSurfaceShrinker
#print axioms LeanGeometry.Ilmanen1995.exists_concentrating_slices_with_projection_covers_of_convergent_zoom
#print axioms LeanGeometry.Ilmanen1995.integral_curvature_of_smooth_proper_flow
#print axioms LeanGeometry.Ilmanen1995.integral_curvature_of_compact_flow
#print axioms LeanGeometry.Ilmanen1995.isProperMap_closed_flow_window_of_annular_meanCurvature
#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate
#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.annular_curvatureEstimate_radius
#print axioms LeanGeometry.Ilmanen1995.exists_integral_curvature_cylinder_of_spacetime_proper_mcf
#print axioms LeanGeometry.Ilmanen1995.smoothFlowArea
#print axioms LeanGeometry.Ilmanen1995.smoothFlowArea_spec
#print axioms LeanGeometry.Ilmanen1995.smoothFlowBallEnergy
#print axioms LeanGeometry.Ilmanen1995.exists_nativeFlowCharts
#print axioms LeanGeometry.Ilmanen1995.contMDiff_nativeFlowSlice
#print axioms LeanGeometry.Ilmanen1995.exists_quadratic_concentration_of_smooth_low_defect_slices
#print axioms LeanGeometry.Ilmanen1995.exists_weakShrinker_quadratic_concentration_of_smooth_low_defect_slices
#print axioms LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionCovers
#print axioms LeanGeometry.Ilmanen1995.exists_gauss_patch_projection_covers_on_selected_smallCurvature_slices
#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.curvatureEnergyMeasure_ball_le_unit_defect_add_quadratic
#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.curvatureEnergyMeasure_ball_le_radial_defect_add_quadratic
#print axioms LeanGeometry.Ilmanen1995.sheetSide
#print axioms LeanGeometry.Ilmanen1995.exists_empty_sheetSide_inter_of_disjoint_frontiers
#print axioms LeanGeometry.Ilmanen1995.sheetSide_subset_of_null_inter
#print axioms LeanGeometry.Ilmanen1995.exists_null_sheetSide_inter_of_embedded_disk_limits
#print axioms LeanGeometry.Ilmanen1995.isLocalExtr_of_null_sheetSide_inter
#print axioms LeanGeometry.Ilmanen1995.tangent_eq_of_embedded_disk_limits
#print axioms LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_eq_half_drift_of_punctured
#print axioms LeanGeometry.Ilmanen1995.surfaceVarifoldFirstVariation_eq_half_drift_of_dominated_sheet
#print axioms LeanGeometry.Ilmanen1995.isWeakStaticSurfaceShrinker_of_punctured

#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.HasProjectionGraphs
#print axioms LeanGeometry.Ilmanen1995.ProperImmersedSurfaceSlice.projectionDiskGraphs_of_cover
#print axioms LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionDiskGraphs
#print axioms LeanGeometry.Ilmanen1995.exists_gauss_patch_projection_disk_graphs_on_selected_smallCurvature_slices
#print axioms LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.mark_gradient_eq_zero
#print axioms LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mark_gradient_eq_zero
#print axioms LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mark_eq_of_support_subset_affinePlane
#print axioms LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.eq_map_of_support_subset_affinePlane
#print axioms LeanGeometry.Ilmanen1995.isOpen_inter_lowerSheetPhase
#print axioms LeanGeometry.Ilmanen1995.inter_frontier_lowerSheetPhase
#print axioms LeanGeometry.Ilmanen1995.inter_interior_closure_lowerSheetPhase
#print axioms LeanGeometry.Ilmanen1995.ae_ne_sheet_height
#print axioms LeanGeometry.Ilmanen1995.tendsto_lowerSheetPhase_volume
#print axioms LeanGeometry.Ilmanen1995.tangent_eq_of_embedded_graph_limits
#print axioms LeanGeometry.Ilmanen1995.IsClassicalShrinkerGraphOn
#print axioms LeanGeometry.Ilmanen1995.isClassicalShrinkerGraphOn_iff
#print axioms LeanGeometry.Ilmanen1995.eqOn_of_ordered_classicalShrinkerGraphs
#print axioms LeanGeometry.Ilmanen1995.ordered_of_ae_limits_disjoint_graphs
#print axioms LeanGeometry.Ilmanen1995.eqOn_of_ae_embedded_shrinker_graph_limits
#print axioms LeanGeometry.Ilmanen1995.eqOn_of_embedded_shrinker_graph_limits
#print axioms LeanGeometry.Ilmanen1995.HasSelectedGaussProjectionCovers.diskGraphs
#print axioms LeanGeometry.Ilmanen1995.sheetFootprint
#print axioms LeanGeometry.Ilmanen1995.lowerSheetPhase
#print axioms LeanGeometry.Ilmanen1995.sheetGraphParam
#print axioms LeanGeometry.Ilmanen1995.particle_gaussian_dissipation
#print axioms LeanGeometry.Ilmanen1995.chart_particle_gaussian_dissipation
#print axioms LeanGeometry.Ilmanen1995.material_particle_gaussian_dissipation
#print axioms LeanGeometry.Ilmanen1995.lintegral_backwardGaussian_zero_le_of_area_ratio
#print axioms LeanGeometry.Ilmanen1995.lintegral_ball_velocity_sq_lt_top_of_particle_gaussian
#print axioms LeanGeometry.Ilmanen1995.meanCurvature_dissipation_of_initial_area_ratio
#print axioms LeanGeometry.Ilmanen1995.smoothFlowArea_eq_lintegral_fiber_card
#print axioms LeanGeometry.Ilmanen1995.gaussian_mass_and_dissipation_of_slicewise_proper_flow
#print axioms LeanGeometry.Ilmanen1995.area_and_meanCurvature_of_slicewise_proper_flow
#print axioms LeanGeometry.Ilmanen1995.integral_curvature_of_slicewise_proper_flow

#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent
#print axioms LeanGeometry.Ilmanen1995.ae_strongSurfaceTangent_of_vague_unit_defect
#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.projection_eq_of_vague_rescale
#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.unique_of_weakStaticShrinker
#print axioms LeanGeometry.Ilmanen1995.exists_measurable_strongTangent_of_vague_unit_defect
#print axioms LeanGeometry.Ilmanen1995.exists_countable_projection_patches_of_strong_tangent
#print axioms LeanGeometry.Ilmanen1995.isCountablySurfaceRectifiable_of_strong_tangent
#print axioms LeanGeometry.Ilmanen1995.IsStationarySurfaceVarifold.mass_eq_plane_of_support_subset
#print axioms LeanGeometry.Ilmanen1995.SurfacePlane.area
#print axioms LeanGeometry.Ilmanen1995.SurfacePlane.area_ball
#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.vague_tendsto_plane_of_weakStaticShrinker
#print axioms LeanGeometry.Ilmanen1995.SurfacePlane.isFiniteMeasureOnCompacts_area
#print axioms LeanGeometry.Ilmanen1995.HasStrongSurfaceTangent.vague_tendsto_area_of_weakStaticShrinker
#print axioms LeanGeometry.Ilmanen1995.support_area_of_vague_unit_defect
#print axioms LeanGeometry.Ilmanen1995.IsWeakStaticSurfaceShrinker.mass_absolutelyContinuous_area
#print axioms LeanGeometry.Ilmanen1995.ae_unit_area_density_of_strong_tangent
#print axioms LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph
#print axioms LeanGeometry.Ilmanen1995.exists_surfaceTangentGraph_of_vague_unit_defect
#print axioms LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.exists_dilated_tangent_field
#print axioms LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution
#print axioms LeanGeometry.Ilmanen1995.HasSurfaceTangentGraph.exists_rectifiableShrinkerEvolution
#print axioms LeanGeometry.Ilmanen1995.HasRectifiableShrinkerEvolution.intervalIntegral_mass
#print axioms LeanGeometry.Ilmanen1995.IsWeakAreaBlowupAt.exists_rectifiable_weakStaticSurfaceShrinker

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut total : Nat := 0
  let mut priv : Nat := 0
  let mut axioms : NameSet := {}
  for name in env.header.moduleNames, data in env.header.moduleData do
    unless (`LeanGeometry.Ilmanen1995).isPrefixOf name do continue
    modules := modules + 1
    for decl in data.constNames do
      for ax in ← Lean.collectAxioms decl do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
          throwError "Unexpected axiom {ax} in {decl} ({name})"
        axioms := axioms.insert ax
      total := total + 1
      if isPrivateName decl then priv := priv + 1
  if total == 0 then throwError "No Ilmanen declarations found"
  logInfo m!"Checked {total} declarations ({priv} private) in {modules} modules. Axioms {axioms.toList}"

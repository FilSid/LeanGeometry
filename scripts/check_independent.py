"""Check the compiler and run independent clients in one project Lake environment."""

import argparse
import json
from pathlib import Path
import re
import shlex
import subprocess
import sys

if __package__:
    from .acceptance import AXIOM_RECORD, ROOT, STANDARD_AXIOMS
else:
    from acceptance import AXIOM_RECORD, ROOT, STANDARD_AXIOMS


# LibraryAxioms.lean has a separate --run invocation. Its output goes in each certificate.
CLIENTS = (
    "OpenGARetirement.lean",
    "QinRetirement.lean",
    "KahlerLecture.lean",
    "KahlerIntegration.lean",
    "KahlerAuxiliary.lean",
    "PaperLibImports.lean",
    "DLSMain.lean",
    "IlmanenFlowAxioms.lean",
    "QValuedAxioms.lean",
    "DLSIntrinsic.lean",
    "GaussianDensityPublic.lean",
    "InitialGaussianPublic.lean",
    "GaussianAxioms.lean",
    "InitialGaussianAxioms.lean",
    "XuZhangAffineDescentApplication.lean",
    "XuZhangAffineDescentClient.lean",
    "XuZhangAffineFiberVolumePreSplit.lean",
    "XuZhangAffineJointFiberVolume.lean",
    "XuZhangAffineWeakDensityClient.lean",
    "XuZhangAffineZeroEndpoints.lean",
    "XuZhangAnalyticBridgeEndpoint.lean",
    "XuZhangAnalyticBridgeFamily.lean",
    "XuZhangAnalyticBridgeProduct.lean",
    "XuZhangAnalyticBridgeSupply.lean",
    "XuZhangBochnerClient.lean",
    "XuZhangBochnerFrameClient.lean",
    "XuZhangBochnerJointClient.lean",
    "XuZhangBochnerProductClient.lean",
    "XuZhangBochnerRegularClient.lean",
    "XuZhangCompact.lean",
    "XuZhangCompactness.lean",
    "XuZhangComplexRigidityBaseline.lean",
    "XuZhangComplexRigidityHolomorphic.lean",
    "XuZhangComplexRigidityTrace.lean",
    "XuZhangCone.lean",
    "XuZhangDirectAligned.lean",
    "XuZhangDirectReview.lean",
    "XuZhangDirectReviewBundle.lean",
    "XuZhangDirectReviewJoint.lean",
    "XuZhangDirectReviewLine.lean",
    "XuZhangEuclideanIngredients.lean",
    "XuZhangEuclideanIntrinsic.lean",
    "XuZhangEuclideanRetraction.lean",
    "XuZhangEuclideanShrinker.lean",
    "XuZhangFanoProductClient.lean",
    "XuZhangFanoProductIngredients.lean",
    "XuZhangFanoProductQuotient.lean",
    "XuZhangFanoProductScalar.lean",
    "XuZhangGrowth.lean",
    "XuZhangHorizontalApplicationClient.lean",
    "XuZhangHorizontalClient.lean",
    "XuZhangHorizontalJointClient.lean",
    "XuZhangHorizontalSourceClient.lean",
    "XuZhangJointSmoothClient.lean",
    "XuZhangJointSmoothEdges.lean",
    "XuZhangJointSmoothFamily.lean",
    "XuZhangLeafAppliedClient.lean",
    "XuZhangLeafOrderDownstream.lean",
    "XuZhangLeafOrderMetric.lean",
    "XuZhangLeafOrderPassage.lean",
    "XuZhangLeafOrderUpstream.lean",
    "XuZhangLeafPiecesClient.lean",
    "XuZhangLeafRadialClient.lean",
    "XuZhangLeafRegularClient.lean",
    "XuZhangLeafVerticalClient.lean",
    "XuZhangMeasure.lean",
    "XuZhangMeasureFiber.lean",
    "XuZhangPotentialGrowth.lean",
    "XuZhangReal.lean",
    "XuZhangRigidityCompactClient.lean",
    "XuZhangRigidityFlowClient.lean",
    "XuZhangRigidityInputRegression.lean",
    "XuZhangRigidityPrereqAudit.lean",
    "XuZhangRigidityProductClient.lean",
    "XuZhangSign.lean",
    "XuZhangSmooth.lean",
    "XuZhangSmoothEndpointsAlignedClient.lean",
    "XuZhangSmoothEndpointsJointClient.lean",
    "XuZhangSmoothEndpointsRegularClient.lean",
    "XuZhangTopology.lean",
    "XuZhangTopologyAnalysis.lean",
    "XuZhangTopologyEndpoint.lean",
    "XuZhangTopologyEquation.lean",
    "XuZhangTopologyEquationAnalysis.lean",
    "XuZhangTopologyPoint.lean",
    "XuZhangTopologyProduct.lean",
    "XuZhangVariance.lean",
)
MCF = "LeanGeometry.GMT.MeanCurvatureFlow."
HUISKEN = "LeanGeometry.Huisken1990."
PROJECTION = MCF + "continuousAt_chart_normalProjection"

# Reviewed client targets from 461f6e95. Keep this independent of the Lean
# source so that shortening both the client and its output cannot drop checks.
GAUSSIAN_TARGETS = {
    "GaussianAxioms.lean": {
        MCF + "inducedMeasure_integral_eq_sum_chart",
        MCF + "normalHessian",
        MCF + "chartMeanCurvatureVector_eq_sum_orthonormal",
        MCF + "normalHessian_comp",
        MCF + "exists_orthonormal_inducedChartFrame",
        MCF + "chartMeanCurvatureVector_comp_basis",
        MCF + "chartMeanCurvatureVector_eq_of_chart_overlap",
        MCF + "normalProjection_eq_sub_dual_sum",
        MCF + "continuousAt_normalHessian",
        MCF + "continuousAt_chartMeanCurvatureVector",
        MCF + "continuous_chartTangentDivergence",
        MCF + "continuous_surfaceDensity",
        MCF + "continuous_chart_transport_and_variation",
        HUISKEN + "SmoothHypersurfaceFlow.gaussianAreaAt",
        HUISKEN + "SmoothHypersurfaceFlow.gaussianAreaAt_nonneg",
        HUISKEN + "SmoothHypersurfaceFlow.gaussianAreaAt_antitoneOn",
        HUISKEN + "SmoothHypersurfaceFlow.exists_gaussianDensity",
        HUISKEN + "SmoothHypersurfaceFlow.radius_limit_iff",
        HUISKEN + "SmoothHypersurfaceFlow.gaussianRatio_monotoneOn",
        HUISKEN + "SmoothHypersurfaceFlow.exists_gaussianDensity_radius",
        PROJECTION,
        MCF + "contDiffOn_centeredBackwardGaussian",
        MCF + "fderiv_centeredBackwardGaussian_time",
        MCF + "gaussian_square_identity",
        MCF + "gaussian_material_space_deriv",
        MCF + "gaussian_divergence_expansion",
        MCF + "gaussian_point_identity",
        MCF + "centered_gaussian_point_identity",
        MCF + "GeneralSmoothFlow",
        MCF + "GeneralSmoothFlow.inducedArea",
        MCF + "GeneralSmoothFlow.normal_velocity_chart",
        MCF + "GeneralSmoothFlow.smooth_chart_position",
        MCF + "GeneralSmoothFlow.smooth_material_position",
        MCF + "GeneralSmoothFlow.chart_position_fderiv_injective",
        MCF + "GeneralSmoothFlow.chart_tangent_linearIndependent",
        MCF + "GeneralSmoothFlow.material_velocity_eq",
        MCF + "GeneralSmoothFlow.smooth_chart_velocity",
        MCF + "GeneralSmoothFlow.continuous_velocity",
        MCF + "GeneralSmoothFlow.chart_position_contDiffOn",
        MCF + "GeneralSmoothFlow.material_spatial_fderiv",
        MCF + "GeneralSmoothFlow.material_frame_linearIndependent",
        MCF + "GeneralSmoothFlow.gaussianAreaAt",
        MCF + "GeneralSmoothFlow.gaussianAreaAt_nonneg",
        MCF + "GeneralSmoothFlow.gaussianAreaAt_antitoneOn",
        MCF + "GeneralSmoothFlow.exists_gaussianDensity",
        MCF + "GeneralSmoothFlow.gaussianRatio_monotoneOn",
        MCF + "GeneralSmoothFlow.exists_gaussianDensity_radius",
        MCF + "GeneralSmoothFlow.gaussianArea_has_nonpositive_derivative",
        MCF + "GeneralSmoothFlow.gaussian_chart_pointwise_comparison",
        MCF + "firstVariation_material_with_cutoff",
        MCF + "sum_integrals_sub_nonpos",
        MCF + "sum_integral_nonpos_of_pointwise_le",
        MCF + "sum_material_firstVariation",
        MCF + "exists_material_partition",
        MCF + "hasDerivAt_integral_chartArea_of_vector_velocity",
        HUISKEN + "SmoothHypersurfaceFlow.gaussianArea_derivative_centered",
        HUISKEN + "HasClosedFirstVariation.translate",
    },
    "InitialGaussianAxioms.lean": {
        MCF + "continuousOn_integral_compact",
        MCF + "tendsto_integral_nhdsGT_of_continuousOn_compact",
        MCF + "GeneralInitialFlow",
        MCF + "GeneralInitialFlow.of_contMDiffOn",
        MCF + "GeneralInitialFlow.inducedArea",
        MCF + "GeneralInitialFlow.immersion_on",
        MCF + "GeneralInitialFlow.smooth_chart_position_on",
        MCF + "GeneralInitialFlow.chart_differential_continuous_cover",
        MCF + "GeneralInitialFlow.chart_position_fderiv_injective_on",
        MCF + "GeneralInitialFlow.chart_tangent_linearIndependent_on",
        MCF + "slice_contDiff",
        MCF + "slice_fderiv_eq_fderivWithin",
        MCF + "continuousOn_slice_fderiv",
        MCF + "continuousOn_slice_fderiv_map",
        MCF + "material_chart_contDiffOn",
        MCF + "inducedGaussianArea_continuousOn",
        MCF + "GeneralInitialFlow.gaussianArea_continuousOn",
        MCF + "GeneralInitialFlow.tendsto_gaussianArea_initial",
        MCF + "GeneralInitialFlow.exists_gaussianDensity",
        MCF + "GeneralInitialFlow.exists_gaussianDensity_radius",
        MCF + "GeneralInitialFlow.gaussianRatio_monotoneOn",
        MCF + "GeneralInitialFlow.gaussianRatio_le_initialArea",
        HUISKEN + "MaterialCoordinates.areaRatio_continuousOn_of_joint_spatial_fderiv",
        MCF + "GeneralInitialFlow.mk",
        MCF + "GeneralInitialFlow.toGeneralSmoothFlow",
        MCF + "GeneralInitialFlow.initial_immersion",
        MCF + "GeneralInitialFlow.position_continuous",
        MCF + "GeneralInitialFlow.chart_differential_continuous",
    },
}


def check_compiler():
    expected = json.loads((ROOT / "docs/upstreams.json").read_text())["project"]["lean_revision"]
    actual = subprocess.check_output(["lean", "--githash"], cwd=ROOT, text=True).strip()
    if not re.fullmatch("[a-f0-9]{40}", actual) or actual != expected:
        raise ValueError(f"Lean revision {actual} differs from docs/upstreams.json ({expected})")
    print("Lean revision", actual, flush=True)


def check_gaussian(path, output):
    names = re.findall(r"^#print axioms (\S+)$", path.read_text(), re.MULTILINE)
    missing = GAUSSIAN_TARGETS[path.name].difference(names)
    if missing:
        raise ValueError(f"Missing named audits in {path.name}: {sorted(missing)}")
    if len(set(names)) != len(names):
        raise ValueError(f"Duplicate named audit in {path.name}")
    records = list(AXIOM_RECORD.finditer(output))
    if not names or [record[1] for record in records] != names:
        raise ValueError(f"Missing or mismatched axiom evidence in {path.name}")
    for record in records:
        if record[2] and set(re.split(r",\s+", record[2])) - STANDARD_AXIOMS:
            raise ValueError(f"Unexpected axiom for {record[1]}")


def run_clients(ci=None):
    directory = ROOT / "test/independent"
    sources = {str(path.relative_to(directory)) for path in directory.rglob("*.lean")}
    expected = {*CLIENTS, "LibraryAxioms.lean"}
    if sources != expected:
        raise ValueError(f"Independent client inventory mismatch: {sorted(sources ^ expected)}")
    if ci == "retirement":
        # This command already runs both mathematical clients and checks
        # their full output against the declared providers and imports.
        subprocess.run([sys.executable, "-B", "scripts/check_kawa.py"], cwd=ROOT, check=True)
    for name in CLIENTS:
        if ci == "retirement" and name in {"KahlerLecture.lean", "KahlerIntegration.lean"}:
            continue
        if ci == "routine" and name == "KahlerAuxiliary.lean":
            # The exact generated names and bodies are dated migration evidence.
            continue
        path = directory / name
        command = ["lean", "-DwarningAsError=true", str(path.relative_to(ROOT))]
        print("Checking", shlex.join(command), flush=True)
        result = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, text=True)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        if name in GAUSSIAN_TARGETS:
            check_gaussian(path, result.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compiler-only", action="store_true", help="verify the compiler before building")
    mode.add_argument("--ci", choices=("routine", "retirement"),
                      help="CI only: use the paper transition selected by the base policy")
    options = parser.parse_args()
    try:
        check_compiler()
        if not options.compiler_only:
            run_clients(options.ci)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        sys.exit(str(error))

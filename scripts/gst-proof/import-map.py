#!/usr/bin/env python3
"""Generate a reproducible import map for the published GST proof lanes."""
import argparse
import re
import subprocess
import tomllib
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LANES = {
    "implication": "GSTHodgeProofSpine",
    "readout": "GSTHodgeProofTransport",
    "scope check": "GSTHodgeProofScope",
    "triangular elimination": "GSTTriangularNativeOrbit",
    "original-X triangular discharge": "GSTHodgeTriangularDischarge",
    "original-X curvature path": "GSTHodgeNativeCurvaturePath",
    "receipts": "GSTHodgeProofReceipts",
    "one-sided orbit bridge": "GSTHodgeOneSidedOrbitBridge",
    "Weil degree-dual arithmetic": "GSTQuadraticBlockOrbit",
    "original-X forward graph": "GSTHodgeWeilForwardOrbit",
    "invariant seed frontier": "GSTHodgeOrbitFrontier",
    "native worldtrace source return": "GSTNativeWorldtraceSourceReturn",
    "native worldtrace orbit landing": "GSTHodgeNativeWorldtraceOrbit",
    "effective Chow budget": "GSTNativeEffectiveChowBudget",
    "relative Gram trace": "GSTRelativeGramTrace",
    "persistent D-fold wave": "GSTPersistentDFold",
    "persistent D-fold graph": "GSTPersistentDFoldGraph",
    "permanent geometry reserve": "GSTPermanentGeometryReserve",
    "S construction field": "GSTSConstructionField",
    "S physical observation": "GSTSPhysical",
    "S rational arithmetic": "GSTSScalar",
    "S ordered fold": "GSTSWave",
    "S closed birth": "GSTSClosedBirth",
    "S fixed word": "GSTSFixedWord",
    "S null collision": "GSTSNullCollision",
    "S null packet": "GSTSNullPacket",
    "S root return": "GSTSRootReturn",
    "S reverse fold": "GSTSReverseFold",
    "S input audit": "GSTSInputAudit",
    "S original return": "GSTSOriginalReturn",
    "S physical repair": "GSTSPhysicalRepair",
    "S continuous return": "GSTSContinuousReturn",
    "S blind": "GSTSBlind",
    "S jet descent": "GSTSJetDescent",
    "S copy": "GSTSCopy",
    "permanent division": "GSTPermanentDivisionOriginal",
    "adjacent sheet equations": "GSTIncidenceFold",
    "adjacent sheet integral coefficients": "GSTIncidenceIntegral",
    "adjacent sheet rational transfer": "GSTIncidenceTransfer",
    "adjacent sheet three edges": "GSTIncidenceThreeEdges",
    "satellite reserve return": "GSTReserveReturn",
    "spectral quadric return": "GSTSpectralReturn",
    "S null rulings": "GSTSNullRulings",
    "permanent Hilbert return": "GSTPersistentHilbertReturn",
    "bounded atomic family return": "GSTHilbertFamilyReturn",
    "cardinal ternary capacity": "GSTCardinalTernaryCapacity",
    "cardinal mixed radix capacity": "GSTCardinalMixedRadixCapacity",
    "cardinal ternary geometry return": "GSTCardinalTernaryGeometryReturn",
    "native curvature path": "GSTNativeCurvaturePath",
    "calibration cancellation": "GSTNativeCalibrationCancellation",
    "local excess branch": "GSTNativeLocalExcessBranch",
    "Weil seed discriminator": "GSTWeilSeedDiscriminator",
    "codimension-one readout": "GSTCodimensionOneReadoutShift",
    "concentration budget": "GSTConcentrationBudget",
    "middle Chow support": "GSTMiddleChowSupportBudget",
    "middle telescoping": "GSTMiddlePrimitiveTelescoping",
    "special cut defect": "GSTSpecialCutDefectBudget",
    "collision recursion": "GSTStrictCollisionRecursion",
    "strict fiber padding": "GSTStrictFiberPadding",
    "owner matching wave birth": "GSTOwnerMatchingWaveBirth",
    "owner affine quotient wave": "GSTOwnerAffineQuotientWave",
    "owner nonabelian reserve": "GSTOwnerNonabelianReserve",
    "owner tagged strict return": "GSTOwnerTaggedStrictReturn",
    "owner subgroup wave fusion": "GSTOwnerSubgroupWaveFusion",
    "owner worldtrace subgroup fusion": "GSTOwnerWorldtraceSubgroupFusion",
    "owner numerical visible fold": "GSTOwnerNumericalVisibleFold",
    "owner residual defect amplification": "GSTOwnerDefectAmplification",
    "owner odd tensor majority": "GSTOwnerOddTensorMajority",
    "owner numerical stage2g": "GSTOwnerNumericalStage2G",
    "owner graded defect amplification": "GSTOwnerGradedDefectAmplification",
    "owner visible algebraic orbit": "GSTOwnerVisibleAlgebraicOrbit",
    "owner exotic gluing": "GSTOwnerExoticGluing",
    "owner exotic trace arc": "GSTOwnerExoticTraceArc",
    "persistent D-fold core": "GSTPersistentDFoldCore",
    "persistent D-fold graph core": "GSTPersistentDFoldGraphCore",
    "owner exotic N-hole": "GSTOwnerExoticNHole",
    "owner exotic persistent wave": "GSTOwnerExoticPersistentWave",
    "owner exotic mixed receipt": "GSTOwnerExoticMixedReceipt",
    "owner exotic navigation": "GSTOwnerExoticNavigation",
    "owner exotic graph wave": "GSTOwnerExoticGraphWave",
    "owner exotic pair collision": "GSTOwnerExoticPairCollision",
    "owner exotic stage2g": "GSTOwnerExoticStage2G",
    "owner exotic jet trace": "GSTOwnerExoticJetTrace",
    "owner exotic observable seam": "GSTOwnerExoticObservableSeam",
    "owner exotic observable graph": "GSTOwnerExoticObservableGraph",
    "owner exotic seam path": "GSTOwnerExoticSeamPath",
    "owner primitive collision": "GSTOwnerPrimitiveCollision",
    "owner partition collision": "GSTOwnerPartitionCollision",
    "owner cyclotomic collision": "GSTOwnerCyclotomicCollision",
    "owner affine graph wave": "GSTOwnerAffineGraphWave",
    "owner prime jet collision": "GSTOwnerPrimeJetCollision",
    "owner prime residual reserve": "GSTOwnerPrimeResidualReserve",
    "owner prime native batch": "GSTOwnerPrimeNativeBatch",
    "owner chamber winding": "GSTOwnerChamberWinding",
    "owner original geometry subspace": "GSTOwnerOriginalGeometrySubspace",
    "owner compressed primitive chamber": "GSTOwnerCompressedPrimitiveChamber",
    "owner Bott support landing": "GSTOwnerBottSupportLanding",
    "owner graph suspension": "GSTOwnerGraphSuspension",
    "owner observable stage2g": "GSTOwnerObservableStage2G",
    "original twelve-cell": "GSTHypothesisSpanningProof",
    "finite line": "GSTFiniteLinePointsGateDischarge",
    "quadric": "GSTQuadricFinalAssembly",
    "original X": "GSTActualXHodgeResidualProjection",
}


# Freeze the proof cone, not the historical corpus. The historical lanes
# remain inspectable, but none may become an import of the active assembly.
ACTIVE = {
    "implication", "readout", "scope check", "triangular elimination",
    "original-X triangular discharge", "original-X curvature path", "receipts", "one-sided orbit bridge",
    "Weil degree-dual arithmetic", "original-X forward graph",
    "invariant seed frontier", "native worldtrace source return", "native worldtrace orbit landing",
}
DIAGNOSTICS = {"S root return", "S original return", "S physical repair", "S continuous return", "S jet descent", "S blind", "S copy", "permanent division", "adjacent sheet equations", "adjacent sheet integral coefficients", "adjacent sheet rational transfer", "adjacent sheet three edges", "satellite reserve return", "spectral quadric return",
               "S construction field", "S physical observation", "S rational arithmetic", "S ordered fold", "S closed birth", "S fixed word",
               "S null collision", "S null packet", "S null rulings",
               "permanent geometry reserve", "persistent D-fold wave", "persistent D-fold graph", "native curvature path", "relative Gram trace", "effective Chow budget", "calibration cancellation",
               "local excess branch", "Weil seed discriminator",
               "codimension-one readout", "concentration budget", "middle Chow support",
               "middle telescoping", "special cut defect", "collision recursion", "strict fiber padding", "owner matching wave birth", "owner affine quotient wave", "owner nonabelian reserve", "owner tagged strict return", "owner subgroup wave fusion", "owner worldtrace subgroup fusion", "owner numerical visible fold", "owner residual defect amplification", "owner odd tensor majority", "owner numerical stage2g", "owner graded defect amplification", "owner visible algebraic orbit", "owner exotic gluing", "owner exotic trace arc", "persistent D-fold core", "persistent D-fold graph core", "owner exotic N-hole", "owner exotic persistent wave", "owner exotic mixed receipt", "owner exotic navigation", "owner exotic graph wave", "owner exotic pair collision", "owner exotic stage2g", "owner exotic jet trace", "owner exotic observable seam", "owner exotic observable graph", "owner exotic seam path", "owner graph suspension", "owner observable stage2g", "owner primitive collision", "owner partition collision", "owner cyclotomic collision", "owner affine graph wave", "owner prime jet collision", "owner prime residual reserve", "owner prime native batch", "owner chamber winding", "owner original geometry subspace", "owner compressed primitive chamber", "owner Bott support landing"}
LEGACY = {"original twelve-cell", "finite line", "quadric", "original X"}
LEGACY_SUFFIXES = ("GSTHypothesisComplete", "GSTHypothesisSpanningProof",
                   "GSTHypothesisSpanningCompilerFace")


def uncomment(text):
    out, i, depth = [], 0, 0
    while i < len(text):
        if text.startswith("/-", i):
            depth, i = depth + 1, i + 2
        elif depth and text.startswith("-/", i):
            depth, i = depth - 1, i + 2
        elif not depth and text.startswith("--", i):
            end = text.find("\n", i)
            i = end if end >= 0 else len(text)
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def imports(path):
    # Lean imports must occur in the header. Do not scan declarations or strings.
    for line in uncomment(path.read_text().partition("\nset_option")[0]).splitlines():
        line = line.strip()
        if line == "prelude" or not line:
            continue
        match = re.fullmatch(r"(?:(?:public|private|meta|all)\s+)*import\s+(.+)", line)
        if not match:
            if line == "module":
                continue
            break
        yield from match[1].split()


def closure(graph, entry):
    visited, stack = set(), [entry]
    while stack:
        name = stack.pop()
        if name not in visited:
            visited.add(name)
            stack.extend(graph[name] - visited)
    return visited


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--format", choices=["markdown", "dot", "inventory"], default="markdown")
    parser.add_argument("--lane", choices=LANES)
    args = parser.parse_args()
    raw = subprocess.check_output(
        ["git", "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", "*.lean"],
        cwd=ROOT,
    )
    files = {name.removesuffix(".lean").replace("/", "."): ROOT / name
             for name in raw.decode().split("\0") if name and (ROOT / name).is_file()}
    graph = {name: set(imports(path)) & files.keys() for name, path in sorted(files.items())}
    registered = Counter(root for lib in tomllib.loads((ROOT / "lakefile.toml").read_text())["lean_lib"]
                         for root in lib.get("roots", []))
    for lane in sorted(ACTIVE | DIAGNOSTICS):
        name = LANES[lane]
        banned = sorted(
            dep for dep in closure(graph, name)
            if dep.startswith("GSTTwelvePoint") or dep in LEGACY_SUFFIXES
        )
        if banned:
            parser.error(f"{name} imports fixed-model proof modules: {', '.join(banned)}")
        if registered[name] != 1:
            parser.error(f"{name} must be registered exactly once, found {registered[name]}")
    selected = {args.lane: LANES[args.lane]} if args.lane else LANES
    scopes = {label: closure(graph, name) for label, name in selected.items()}
    if args.format == "inventory":
        active = set.union(*(closure(graph, LANES[x]) for x in ACTIVE))
        diagnostics = set.union(*(closure(graph, LANES[x]) for x in DIAGNOSTICS))
        legacy = {x: closure(graph, LANES[x]) for x in LEGACY}
        print("# GST Lean module inventory\n")
        print("Generated by `python3 scripts/gst-proof/import-map.py --format inventory`.")
        print("The lane classification is import reachability, not a theorem-validity claim.\n")
        print(f"Total modules: {len(graph)}; active cone: {len(active)}; diagnostic-only cone: {len(diagnostics - active)}.\n")
        print("| Module | Role | Historical lanes | Local imports | Lake roots |")
        print("|---|---|---|---:|---:|")
        for n in sorted(graph):
            role = "active" if n in active else "diagnostic" if n in diagnostics else "research/archive"
            history = ", ".join(x for x in sorted(legacy) if n in legacy[x]) or "—"
            path = files[n].relative_to(ROOT).as_posix()
            print(f"| [{n}](../../{path}) | {role} | {history} | {len(graph[n])} | {registered[n]} |")
    elif args.format == "dot":
        print('digraph GST {\n  rankdir=LR;')
        for name in sorted(set.union(*scopes.values())):
            print(f'  "{name}";')
            for dep in sorted(graph[name]):
                print(f'  "{name}" -> "{dep}";')
        print("}")
    else:
        print(f"Lean modules inventoried: **{len(graph)}**. Counts exclude Mathlib and other external packages.\n")
        print("| Lane | Entry module | Direct local imports | Transitive local dependencies |")
        print("|---|---|---:|---:|")
        for label, name in selected.items():
            print(f"| {label} | [{name}](../../{name}.lean) | {len(graph[name])} | {len(scopes[label]) - 1} |")


if __name__ == "__main__":
    main()

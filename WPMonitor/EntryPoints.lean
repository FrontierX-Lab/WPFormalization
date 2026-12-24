import VersoBlueprint.PreviewManifest
import WPMonitor.Blueprint

open Verso Doc
open Verso.Genre Manual

namespace WPMonitor.EntryPoints

@[noinline] def runCircle (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Circle) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runIntersection (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Intersection) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runGamma (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Gamma) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runHyperbolic (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Hyperbolic) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runProbability (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Probability) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runFormalImplicit (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.FormalImplicit) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runProjectiveTriple (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.ProjectiveTriple) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runPlanarJordan (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.PlanarJordan) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runBessel (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.Bessel) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runComplexAnalysis (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.ComplexAnalysis) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runPainleveIdentities (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.PainleveIdentities) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runFiniteGraph (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.FiniteGraph) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runVolumeAsymptotics (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.VolumeAsymptotics) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runNefFoundations (rest : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Projects.NefFoundations) rest
      (extensionImpls := by exact extension_impls%)

@[noinline] def runDefault (args : List String) : IO UInt32 :=
    Informal.PreviewManifest.blueprintMainWithPreviewData
      (%doc WPMonitor.Blueprint) args
      (extensionImpls := by exact extension_impls%)

end WPMonitor.EntryPoints

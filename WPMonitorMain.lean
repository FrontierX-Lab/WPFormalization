import WPMonitor.EntryPoints

def main (args : List String) : IO UInt32 :=
  match args with
  | "--project" :: "S2-CIRCLE" :: rest => WPMonitor.EntryPoints.runCircle rest
  | "--project" :: "S2-DVV-UNIQUE" :: rest => WPMonitor.EntryPoints.runIntersection rest
  | "--project" :: "S2-GAMMA-LOW" :: rest => WPMonitor.EntryPoints.runGamma rest
  | "--project" :: "S2-HYP-ORBIT" :: rest => WPMonitor.EntryPoints.runHyperbolic rest
  | "--project" :: "S2-PROBABILITY" :: rest => WPMonitor.EntryPoints.runProbability rest
  | "--project" :: "S2-FORMAL-IMPLICIT" :: rest => WPMonitor.EntryPoints.runFormalImplicit rest
  | "--project" :: "S2-PROJECTIVE-TRIPLE" :: rest => WPMonitor.EntryPoints.runProjectiveTriple rest
  | "--project" :: "S2-PLANAR-JORDAN" :: rest => WPMonitor.EntryPoints.runPlanarJordan rest
  | "--project" :: "S2-BESSEL" :: rest => WPMonitor.EntryPoints.runBessel rest
  | "--project" :: "S2-COMPLEX-ANALYSIS" :: rest => WPMonitor.EntryPoints.runComplexAnalysis rest
  | "--project" :: "S2-PAINLEVE-IDENTITIES" :: rest => WPMonitor.EntryPoints.runPainleveIdentities rest
  | "--project" :: "S2-FINITE-GRAPH" :: rest => WPMonitor.EntryPoints.runFiniteGraph rest
  | "--project" :: "S2-VOLUME-ASYMPTOTICS" :: rest => WPMonitor.EntryPoints.runVolumeAsymptotics rest
  | "--project" :: "S2-NEF-FOUNDATIONS" :: rest => WPMonitor.EntryPoints.runNefFoundations rest
  | "--project" :: project :: _ => do
    IO.eprintln s!"Unknown Monitor Project: {project}"
    pure 1
  | _ => WPMonitor.EntryPoints.runDefault args

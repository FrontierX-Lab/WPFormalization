import Papers.WP.Proof.Local.PositiveGenusCutCount.Window

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
universe u v w z
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace WP.V5.Local.LabelledPositiveCount
open WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.RootedClasses WP.V5.Stage1.RootedNonleading
open WP.V5.Local.PositiveGenusWindow WP.V5.Local.PositiveCutCount
open WP.V5.Local.ParabolicMean

/-- Every bounded ordered incidence map is retained. An index is finite
coordinate data only, with no geometric conclusion or orbit tag. -/
abbrev GraphIndex (K M : ℕ) :=
  Σr : Fin (K+1),Σq : Fin (K+2),
    Fin q.val×Fin (M+1)×Fin (M+1)×(Fin r.val×Fin 2→Fin q.val)

def graphSkeleton {K M : ℕ} (i : GraphIndex K M) : CutSkeleton i.1.val i.2.1.val :=
  ⟨i.2.2.2.2.2⟩

def graphRoot {K M : ℕ} (i : GraphIndex K M) : Fin i.2.1.val :=i.2.2.1

def graphGenus {K M : ℕ} (i : GraphIndex K M) : ℕ :=i.2.2.2.1.val

def graphCusps {K M : ℕ} (i : GraphIndex K M) : ℕ :=i.2.2.2.2.1.val

/-- The actual connected-star, positive genus and stability predicates. -/
def Valid {K M : ℕ} (i : GraphIndex K M) : Prop :=
  (graphSkeleton i).Connected ∧
  (∀e,(graphSkeleton i).edgeVertex (e,0)=graphRoot i ∨
    (graphSkeleton i).edgeVertex (e,1)=graphRoot i) ∧
  0<graphGenus i ∧ Stable (graphGenus i) ((graphSkeleton i).degree (graphRoot i)+graphCusps i)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

def graphBoxCount (T : MulticurveTopology.{u,v,w,z} G H)
    {K M : ℕ} (i : GraphIndex K M) (W : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  subsetStatistic T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i)
    (rootedClassSet T (graphSkeleton i) {graphRoot i} (fun _=>graphGenus i) (fun _=>graphCusps i))
    (pantsWindowTest (fun _=>Icc (0:ℝ) W)) X

def positiveGraphTerm (T : MulticurveTopology.{u,v,w,z} G H)
    {K M : ℕ} (i : GraphIndex K M) (W : ℝ)
    {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  if Valid i then graphBoxCount T i W X else 0

def allPositiveGraphCount (T : MulticurveTopology.{u,v,w,z} G H)
    (K M : ℕ) (W : ℝ) {g n : ℕ} (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ :=
  ∑i : GraphIndex K M,positiveGraphTerm T i W X

theorem measurable_graphBoxCount (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {K M : ℕ} (i : GraphIndex K M) (W : ℝ) (g n : ℕ) :
    Measurable (graphBoxCount T i W (g:=g) (n:=n)) :=
  subsetStatistic_measurable T _ _ _ _ MI _
    (pantsWindowTest_measurable _ (fun _=>measurableSet_Icc))

theorem measurable_positiveGraphTerm (T : MulticurveTopology.{u,v,w,z} G H)
    (MI : MirzakhaniIntegration G H T) {K M : ℕ} (i : GraphIndex K M) (W : ℝ) (g n : ℕ) :
    Measurable (positiveGraphTerm T i W (g:=g) (n:=n)) := by
  unfold positiveGraphTerm
  split_ifs
  · exact measurable_graphBoxCount T MI i W g n
  · exact measurable_const

end WP.V5.Local.LabelledPositiveCount

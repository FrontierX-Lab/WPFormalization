import Papers.WP.Proof.Critical.CutMaskedRecordingCount
import Papers.WP.Proof.Combinatorics.CarrierCut.Connectivity
import Papers.WP.Proof.Critical.CutBoundedComponentRealization

/-! Literal global actual cut-window records, not a selected list supplied by
source data. All original ordered edges, orbit and marked component survive. -/
noncomputable section
set_option autoImplicit false
open scoped Classical
universe u v w z
namespace WP.V5.Stage1.GlobalRecording
open Set WP.External WP.Critical WP.Critical.ShortConfiguration
open WP.Critical.CutGraphOrbits
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)
  {g n r : ℕ}

abbrev CutWindow (o : T.Orbit g n r) (W : ℝ) (X : G.Moduli g n (fun _ => 0)) :=
  {κ : Fin r → H.Primitive g n X // T.orbitMem o X κ ∧
    (fun i => H.length (κ i)) ∈ cutLengthBox r W}

abbrev RootVertex (o : T.Orbit g n r) (C : ℝ) :=
  {c : Fin (T.cut o).components //
    ((complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c) : ℕ) : ℝ) ≤ C ∧
    ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c}

abbrev RootRecord (r : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _ => 0)) :=
  Σ o : T.Orbit g n r, CutWindow T o W X × RootVertex T o C

abbrev GlobalPool (K : ℕ) (W C : ℝ) (X : G.Moduli g n (fun _ => 0)) :=
  Σ r : PositiveCutSize K, RootRecord T r.val.val W C X

/-- The marked-root multiplicity is an explicit finite filter of the SAME
cut. It has no curve count, desired expectation or law as an interface field. -/
def rootMultiplicity (o : T.Orbit g n r) (C : ℝ) : ℕ :=
  (Finset.univ.filter (fun c : Fin (T.cut o).components =>
    ((complexity ((T.cut o).genus c) ((T.cut o).boundaryCount c) : ℕ) : ℝ) ≤ C ∧
    ∀ e : Fin r, ∃ b : Fin 2, (T.cut o).edgeVertex (e,b)=c)).card

lemma rootMultiplicity_card (o : T.Orbit g n r) (C : ℝ) :
    rootMultiplicity T o C = Fintype.card (RootVertex T o C) := by
  simp only [rootMultiplicity,Fintype.card_subtype]

end WP.V5.Stage1.GlobalRecording

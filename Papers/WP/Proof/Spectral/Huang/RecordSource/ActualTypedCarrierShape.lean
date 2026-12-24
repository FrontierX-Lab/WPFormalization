import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierDescriptor
import Papers.WP.Proof.Local.ActualStarOrbitalValues.Source

/-! Direct classification of the fixed-type original filling count by all
genuine numerical cut descriptors. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z
namespace WP.V5.Spectral.TypedCarrier

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.WindowRecords WP.V5.RootedWindows
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.StarOrbitalValues WP.V5.StarOrbitalCut WP.V5.GenuineChildCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

variable {Psi : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} Psi}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hcA : CompleteAmbient A)
  {SB : SourceBundle A hcA} (W₀ : ClassicalWPSource SB)
  (Top : MulticurveTopology.{u, v, w, z} G H) {g n r : ℕ}
  (beta : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

open scoped _root_.Classical in
def orbitalAtPiece {B : BorderedGeometry.{u, w}} (Q : IntrinsicPiece B)
    (f : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∑ α ∈ (Q.model.curves.short T).filter (FullFilling Q.model Q.boundary),
    ∑ ν ∈ Finset.Icc 1 ⌊T / Q.model.curves.length α⌋₊,
      Q.model.curves.length α * f ((ν : ℝ) * Q.model.curves.length α) /
        Real.sinh ((ν : ℝ) * Q.model.curves.length α / 2)

open scoped _root_.Classical in
/-- On each geometrically realized ordered cut of descriptor D, sum the
original filling statistic on every actual root of the selected type. -/
def actualTypedStarShape (D : MulticurveCutData n r) (W : ℝ) (h a k : ℕ)
    (f : ℝ → ℝ) (T : ℝ) (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  let B := A.model g n X
  let cB := hcA g n X
  let l := chosenSourceLift B.surface
  ∑' s : Window B r W,
    if Nonempty (MulticurveCutData.Isomorphism (descriptor B cB l (beta X) s) D)
    then
      ∑ c ∈ Finset.univ.filter (fun c =>
        (∀ e : Fin r, ∃ b : Fin 2, (descriptor B cB l (beta X) s).edgeVertex (e, b) = c) ∧
          carrierTypeMatch (descriptor B cB l (beta X) s) c h a k),
        ENNReal.ofReal (orbitalAtPiece (piece B cB l (beta X) s c) f T)
    else 0

set_option maxHeartbeats 0 in
-- The reindexing compares the original ordered windows and typed cut shapes.
open scoped _root_.Classical in
private theorem ordered_typed_eq_shapes (W : ℝ) (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ)
    (X : G.Moduli g n (fun _ => 0)) :
    let B := A.model g n X
    let cB := hcA g n X
    let l := chosenSourceLift B.surface
    (∑' x : OrderedRoot B cB l (beta X) r W,
      if originalCarrierRecordMatches B cB l (beta X) (canonicalRecord B cB l (beta X) x) h a k
      then ENNReal.ofReal (orbitalAtPiece (piece B cB l (beta X) x.1 x.2.val) f T) else 0) =
    ∑ o : Top.Orbit g n r, actualTypedStarShape A hcA beta (Top.cut o) W h a k f T X := by
  dsimp only
  let B := A.model g n X
  let cB := hcA g n X
  let l := chosenSourceLift B.surface
  simp_rw [canonical_record_type_eq_descriptor]
  rw [ENNReal.tsum_sigma']
  unfold actualTypedStarShape
  dsimp only
  conv_rhs => rw [← tsum_fintype (L := SummationFilter.unconditional _), ENNReal.tsum_comm]
  apply tsum_congr
  intro s
  conv_rhs => rw [tsum_fintype]
  obtain ⟨o, ho, hunique⟩ := WP.V5.Stage1.TrueCutExpectation.exists_unique_catalogue
    A Top hcA X (beta X) s
  rw [Finset.sum_eq_single o]
  · rw [ite_eq_left ho, tsum_fintype]
    let D := descriptor B cB l (beta X) s
    let incident (c : Fin D.components) := ∀ e : Fin r, ∃ b : Fin 2, D.edgeVertex (e, b) = c
    let V (c : Fin D.components) := ENNReal.ofReal (orbitalAtPiece (piece B cB l (beta X) s c) f T)
    change (∑ c : {c : Fin D.components // incident c},
      if carrierTypeMatch D c.val h a k then V c.val else 0) =
      ∑ c ∈ Finset.univ.filter (fun c => incident c ∧ carrierTypeMatch D c h a k), V c
    let selected (c : Fin D.components) := carrierTypeMatch D c h a k
    calc
      _ = ∑ c ∈ Finset.univ.filter incident, if selected c then V c else 0 :=
        (Finset.sum_subtype (p := incident) (Finset.univ.filter incident)
          (by intro c; simp only [Finset.mem_filter, Finset.mem_univ, true_and])
          (fun c => if selected c then V c else 0)).symm
      _ = ∑ c ∈ (Finset.univ.filter incident).filter selected, V c :=
        (Finset.sum_filter _ _).symm
      _ = _ := by simp only [Finset.filter_filter, selected, and_comm]
  · intro p _hp hp
    exact ite_eq_right (fun hIso => hp (hunique p hIso))
  · intro hn
    exact (hn (Finset.mem_univ o)).elim

set_option maxHeartbeats 0 in
-- The two typed sums use the same source groups and original volume data.
open scoped _root_.Classical in
include W₀ in
/-- The literal fixed-type original carrier orbital groups into the finite
actual typed shapes, with the true physical ordering multiplicities. -/
theorem original_typed_carrier_eq_finite_shapes (hg : WP.Stable g n)
    (h a k : ℕ) (f : ℝ → ℝ) (T : ℝ) (L : ℕ) (hL : ⌊2 * T / Real.pi⌋₊ + 2 ≤ L)
    (X : G.Moduli g n (fun _ => 0)) :
    originalTypedCarrierOrbitalNN (A.model g n X) (hcA g n X)
      (chosenSourceLift (A.model g n X).surface) (beta X) h a k f T =
    ∑ r ∈ Finset.range (L + 1), (r.factorial : ℝ≥0∞)⁻¹ *
      ∑ o : Top.Orbit g n r, actualTypedStarShape A hcA beta (Top.cut o) (2 * T) h a k f T X := by
  rw [original_typed_carrier_eq_finite_ordered W₀ (A.model g n X) (hcA g n X)
    (SB.regularity g n hg X)
    (chosenSourceLift (A.model g n X).surface) (beta X) h a k f T L hL]
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  exact ordered_typed_eq_shapes A hcA Top beta (2 * T) h a k f T X

end WP.V5.Spectral.TypedCarrier

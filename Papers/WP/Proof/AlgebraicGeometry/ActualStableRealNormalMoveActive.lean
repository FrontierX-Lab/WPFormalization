import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallRotate

/-! Moving both ends of a chord by one deck transformation preserves activity. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

open WP.V5.Local.WPSource

theorem value_inner (a b c d : Deck R.val) :
    value (MulAut.conj d a) (MulAut.conj d b) (MulAut.conj d c) (BorderedWP.toMarkedClass ρ) =
      value a b c (BorderedWP.toMarkedClass ρ) := by
  change read (ρ.val.hom _) (ρ.val.hom _) (ρ.val.hom _) =
    read (ρ.val.hom _) (ρ.val.hom _) (ρ.val.hom _)
  simp only [MulAut.conj_apply,map_mul,map_inv,read_conjugate]

theorem passing_inner (a b d : Deck R.val) :
    passing (d * a * d⁻¹) (d * b * d⁻¹) (BorderedWP.toMarkedClass ρ) ↔
      passing a b (BorderedWP.toMarkedClass ρ) := by
  have hh (u v : Deck R.val) : apart (MulAut.conj d u) (MulAut.conj d v) ↔ apart u v := by
    simp only [apart,← map_inv,ne_eq,EmbeddingLike.apply_eq_iff_eq]
  change passing (MulAut.conj d a) (MulAut.conj d b) _ ↔ _
  unfold passing
  rw [(MulAut.conj d).surjective.forall]
  simp only [← map_inv,← map_mul,hh,value_inner]

theorem run_wall (A : BoundaryWall C) : ∃ a, Runs o ho A (δ a) := by
  obtain ⟨i,hi⟩ := wall_period ρ l o ho A
  obtain ⟨u,hu⟩ := negative_exists hG o ho A hi
  refine ⟨(δ).symm u,?_⟩
  rw [MulEquiv.apply_symm_apply]
  exact ⟨_,hi,Or.inr hu⟩

include hL in
theorem active_move (u : l.group) :
    active (event hG o ho (move hG u A)) (move hG u B) ↔ active (event hG o ho A) B := by
  obtain ⟨d,rfl⟩ := (δ).surjective u
  obtain ⟨a,hA⟩ := run_wall ρ l o ho A
  obtain ⟨b,hB⟩ := run_wall ρ l o ho B
  have ha := run_label ρ l o ho hA
  have hb := run_label ρ l o ho hB
  rw [active_passing ρ l hL o ho (labelled_conj ha d) (labelled_conj hb d)
    (runs_conj ρ l hL o ho ha hA d) (runs_conj ρ l hL o ho hb hB d),
    active_passing ρ l hL o ho ha hb hA hB, passing_inner]

theorem run_fix {u : l.group} (h : Runs o ho A u) : move hG u A = A := by
  obtain ⟨d,rfl⟩ := (δ).surjective u
  exact wall_translate ρ l (axis_runs ρ l o ho h) (axis_runs ρ l o ho h) (by group)

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal

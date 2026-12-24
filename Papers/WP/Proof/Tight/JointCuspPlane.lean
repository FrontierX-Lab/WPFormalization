import Papers.WP.Proof.Tight.JointCuspDisk
import Papers.WP.Proof.Tight.JointCuspGerm

/-! The true child punctured plane, with its based axis and all finite peripheral loops. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.CuspPlane
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open WP.V5.BoundaryRelabelProposal WP.V5.Local.CoreMarking WP.V5.ActualCutFibre WP.V5.ReindexedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open WP.Geometry.HyperbolicCusps
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
open TightMoments WP.V5.Stage1.CoherentLift
open Protected CuspDefect CuspShore

open PrunedWeights WP.V5.Local.BorderedWP CuspAxisTest
open CuspChallenge WP.V5.Local.BasedCarrier
open scoped unitInterval
open CuspOrient CuspStraight CuspAtlas CuspPassage CuspSecant
open WP.V5.Local.Statements CuspPartition CuspInner
open CuspLens
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Topology.PlanarJordanBridge

variable {Δ : SurfaceGroup} {S : CofiniteSurfaceGroup} {n : ℕ}
  (b : ActualSimpleOriginalCurve Δ) (Q : PeripheralSystem S.val (n + 1))
  (map₀ : Deck S.val →* Deck Δ) (W : ℍ ≃ₜ ℍ)

local notation "τ" => b.val.period
local notation "γ" => b.val.axis
local notation "d₀" => b.val.deck

def Chart : Prop := ∀ (d : Deck S.val) (z : ℍ), W ((d : PSL2) • z) = (map₀ d : PSL2) • W z

def axis : C(I, ℍ) :=
  ⟨fun t => W.symm ((γ) (t.val * (τ))), W.symm.continuous.comp
    (b.val.isometry.continuous.comp (continuous_subtype_val.mul continuous_const))⟩

lemma ends : axis b W 0 ≠ axis b W 1 := by
  intro h
  have he : (0 : ℝ) * (τ) = 1 * (τ) := b.val.isometry.injective (W.symm.injective h)
  rw [zero_mul, one_mul] at he
  exact b.val.period_pos.ne he

variable (l : SL2Lift (Deck S.val))
local notation "π₀" => WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group

lemma fibres (h : Chart map₀ W) (z w : ℍ) :
    (π₀) (W.symm z) = (π₀) (W.symm w) ↔ ∃ u, (map₀ u : PSL2) • z = w := by
  rw [← (liftHomeomorph S.val l).injective.eq_iff]
  change projection S.val (W.symm z) = projection S.val (W.symm w) ↔ _
  rw [projection_eq_iff]
  apply exists_congr
  intro u
  change (u : PSL2) • W.symm z = W.symm w ↔ _
  rw [← W.injective.eq_iff, h, W.apply_symm_apply, W.apply_symm_apply]

lemma closed (h : Chart map₀ W) (hb : ∃ d, map₀ d = d₀) :
    (π₀) (axis b W 0) = (π₀) (axis b W 1) := by
  obtain ⟨d, hd⟩ := hb
  refine (fibres map₀ W l h ((γ) (0 * (τ))) ((γ) (1 * (τ)))).mpr ⟨d, ?_⟩
  rw [hd, zero_mul, one_mul, b.val.translates, zero_add]

lemma simple (h : Chart map₀ W) : InjOn ((π₀) ∘ axis b W) (Ico (0 : I) 1) := by
  intro t ht u hu he
  obtain ⟨d, hd⟩ := (fibres map₀ W l h ((γ) (t.val * (τ))) ((γ) (u.val * (τ)))).mp he
  have h₀ {s : I} (hs : s ∈ Ico (0 : I) 1) : s.val * (τ) ∈ Ico (0 : ℝ) (τ) := by
    refine ⟨mul_nonneg s.property.1 b.val.period_pos.le, ?_⟩
    simpa only [one_mul] using
      (mul_lt_mul_of_pos_right (show s.val < 1 from hs.2) b.val.period_pos)
  have hπ : projection Δ ((γ) (t.val * (τ))) = projection Δ ((γ) (u.val * (τ))) :=
    (projection_eq_iff Δ _ _).mpr ⟨map₀ d, hd⟩
  have htu := (CuspGuard.simple b).1 0 (h₀ ht) (h₀ hu) hπ
  exact Subtype.ext (mul_right_cancel₀ b.val.period_pos.ne' htu)

variable [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]

include l in
theorem chart (D : ReferencePants S Q 0) (h : Chart map₀ W) (hb : ∃ d, map₀ d = d₀) :
    ∃ (F : C(ℍ, ℂ)) (i : Fin n),
      (∀ t : I, F ((γ) (t.val * (τ))) = (circleParam t.val).val) ∧ (∀ z, F z ≠ 0) ∧
      (∀ z w, F z = F w ↔ ∃ u, (map₀ u : PSL2) • z = w) ∧
      ∀ j, j ≠ i → ∃ (G : C(I, ℍ)) (g : C(I, ℂ)),
        G 1 = (map₀ (Q.generator j.castSucc) : PSL2) • G 0 ∧
        (∀ t, Complex.exp (g t) = F (G t)) ∧ g 0 = g 1 := by
  obtain ⟨E, i, hi, he⟩ := CuspDisk.normalize Q l D (axis b W)
    (closed b map₀ W l h hb) (ends b W) (simple b map₀ W l h)
  let F := (CuspGerm.plane Q l E).comp (⟨W.symm, W.symm.continuous⟩ : C(ℍ, ℍ))
  refine ⟨F, i, he, (fun z => CuspGerm.nonzero Q l E i hi (W.symm z)), ?_, ?_⟩
  · intro z w
    exact (CuspDisk.injective Q l E).eq_iff.trans (fibres map₀ W l h z w)
  intro j hj
  obtain ⟨G, g, hG, hg, h0⟩ := CuspGerm.closed_log Q l E i j hi hj
  refine ⟨(⟨W, W.continuous⟩ : C(ℍ, ℍ)).comp G, g, ?_, fun t => ?_, h0⟩
  · change W (G 1) = (map₀ (Q.generator j.castSucc) : PSL2) • W (G 0)
    rw [hG, h]
  change Complex.exp (g t) = CuspGerm.plane Q l E (W.symm (W (G t)))
  rw [W.symm_apply_apply, hg]

end WP.V5.GenuineChildCut.CuspPlane
end

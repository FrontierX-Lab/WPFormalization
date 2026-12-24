import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThinGraftGate

/-! On every sewn surface the remaining conditions are exactly the child conditions. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open WP.External.TopPairing (insertionCoeff)

namespace Sparse

variable (P : PsiTheory)

open WP.External WP.V5.GenuineChildCut WP.V5.Local WP.V5.Local.FN
open Leading Leading.Fixed Leading.Fixed.Trinion WP.V5.BoundaryRelabelProposal
open MeasureTheory Filter Set Function
open scoped ENNReal UpperHalfPlane

namespace Graft

variable {S : Fixed} {i j : Fin S.n} {w : S.Words} {R : ℝ}
variable (hi : S.L i = 0) (hj : S.L j = 0) (h : Ends S i j w) (hR : R ≤ ShortExit.bound)

open MulAction

local notation "H" => stabilizer S.G w

variable {Z : Fin 1 → Fixed} {x : PositiveLengths 1} {p : twists Z 1 → S.X}
variable (e : (Z 0).Words → S.Words) (B : Tests (Z 0))
variable (K : Leading.Fixed.Cutting (S := S) (MulAction.stabilizer S.G w) Z x p)
    (he : ∀ u v, lengths (p u) (e v) = lengths (u.2 0) v)

include hi hj h hR K he in
theorem graft_iff (hB : Invariant B) (u : twists Z 1) (hu : lengths (p u) w ∈ Ioo 0 R) :
    lengths (p u) ∈ graft w R e B ↔ lengths (u.2 0) ∈ B := by
  constructor
  · rintro ⟨a,ha,hb⟩
    have hs : a • w = w := congrArg Subtype.val
      (Mixed.single hi hj h hR (p u) (v := ⟨a • w,a,rfl⟩)
        (u := ⟨w,1,one_smul _ _⟩) ha hu)
    let b : (H) := ⟨a⁻¹,(H).inv_mem (mem_stabilizer_iff.mpr hs)⟩
    obtain ⟨⟨g,n⟩,hg⟩ := K.index_surjective h.free b
    let z : twists Z 1 := (K.offset g u.2 + physicalTwistPeriodVector x n + u.1,g • u.2)
    have hz : p z = a⁻¹ • p u := (K.index_action g n u.1 u.2).trans
      (congrArg (fun c : (H) => c • p u) hg)
    have hv : (fun v => lengths (p u) (a • e v)) = lengths (z.2 0) := by
      funext v
      rw [← he z v,hz]
      exact congrArg Prod.snd (readWords_move (p u) a (e v)).symm
    rw [hv] at hb
    exact (on_orbit hB (g 0) (u.2 0)).mp hb
  intro hb
  refine ⟨1,by rwa [one_smul],?_⟩
  simpa only [one_smul,he] using hb

include hi hj h hR K he in
theorem gate_child (hB : Invariant B) (hx : x.val 0 ∈ Ioo 0 R)
    (hr : ∀ u, lengths (p u) w = x.val 0) (u : twists Z 1) :
    gate w R (graft w R e B) (p u) =
      (event B).indicator (1 : (Z 0).Q → ℝ≥0∞) ((Z 0).proj (u.2 0)) := by
  have hu : lengths (p u) w ∈ Ioo 0 R := (hr u).symm ▸ hx
  have hf : S.proj (p u) ∈ event (graft w R e B) ↔ (Z 0).proj (u.2 0) ∈ event B :=
    (on_proj (invariant_graft _ _ _ _) _).trans
      ((graft_iff hi hj h hR e B K he hB u hu).trans (on_proj hB _).symm)
  have h₀ : first R (readWords (p u) w) = 1 := indicator_of_mem hu _
  rw [gate,h₀,one_mul]
  by_cases hb : (Z 0).proj (u.2 0) ∈ event B
  · rw [indicator_of_mem hb,indicator_of_mem (hf.mpr hb)]
    rfl
  rw [indicator_of_notMem hb,indicator_of_notMem (mt hf.mp hb)]

end Graft

end Sparse

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

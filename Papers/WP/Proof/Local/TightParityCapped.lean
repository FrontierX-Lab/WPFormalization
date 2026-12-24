import Papers.WP.Proof.Local.TightParityGluing
import Papers.WP.Proof.Tight.ProtectedCappedClasses

/-! A character equal to the half-turn on every cut curve, even after filling. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.V5.GenuineChildCut.TightParity
open Set Function MeasureTheory External
open scoped UpperHalfPlane MatrixGroups ENNReal
open WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.CutTree WP.V5.Local.CuspLabels
open WP.V5.Local.MarkedReference WP.V5.Stage1.DisjointCarriers
open WP.V5.Spectral.ActualCuspCountProof
open Protected
variable {n k : ℕ} {R : CofiniteSurfaceGroup} (P : PeripheralSystem R.val n)

theorem all (u : Fin k → PSLAxis R.val) (h : Dual P u) :
    ∃ F : Deck R.val →* Values, (∀ i, F (P.generator i) = 1) ∧
      ∀ j, F (u j).deck = bit := by
  choose f hf ha using h
  refine ⟨∏ i, f i, fun i => ?_, fun j => ?_⟩
  · simp [MonoidHom.finsetProd_apply, hf]
  rw [MonoidHom.finsetProd_apply, Fintype.prod_eq_single j]
  · rw [ha, tag, ite_eq_left rfl]
  intro i h
  rw [ha, tag, ite_eq_right h]

theorem cap {p : ℕ} {Q : PeripheralSystem R.val (p + n)}
    (F : Deck R.val →* Values) (hf : ∀ i, F (Q.generator i) = 1)
    {a b : Deck R.val}
    (he : cappedWord (p := p) (k := n) Q (referenceUnorientedWord a) =
      cappedWord (p := p) (k := n) Q (referenceUnorientedWord b))
    (ha : F a = bit) : F b = bit := by
  let f : Quot (fillRelation (p := p) (k := n) Q) → Prop :=
    Quot.lift (fun x => F x = bit) (by
      rintro x y (h|h)
      · exact propext ⟨same F h bit_inv,
          same F (pslConjugateOrInverse_equivalence.symm h) bit_inv⟩
      have hk : Subgroup.normalClosure (range fun j : Fin n => Q.generator (j.natAdd p)) ≤
          F.ker := by
        apply Subgroup.normalClosure_le_normal
        rintro _ ⟨j, rfl⟩
        exact hf _
      have hxy : F (x * y⁻¹) = 1 := hk h
      rw [map_mul, map_inv, mul_inv_eq_one] at hxy
      exact congrArg (fun z => z = bit) hxy)
  exact Eq.mp (congrArg f he) ha

theorem three {G : Type} [Group G] (F : G →* Values) {x y : G}
    (hx : F x = bit) (hy : F y = bit) (he : F (x * y) = bit) : False := by
  have h : bit * bit = 1 := by simpa only [bit_inv] using mul_inv_cancel bit
  rw [map_mul, hx, hy, h] at he
  exact bit_ne he.symm

end WP.V5.GenuineChildCut.TightParity
end

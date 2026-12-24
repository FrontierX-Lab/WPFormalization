import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MarkedEscapingCyclicClass
import Papers.WP.Proof.Local.BorderedSource.OrientedCofiniteQuotientLift
import Papers.WP.Proof.Local.CoreEndsDictionary.CuspClasses
import Papers.WP.Proof.Local.GenuineCutFamily.Cusp
import Papers.WP.Proof.Geometry.HyperbolicCoincidentPrimitiveClasses

/-! A complete finite list of actual target end circuits uniquely
identifies the original peripheral labels of an oriented marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.BorderedSource

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN WP.V5.Local.Joint
open WP.V5.Stage1.CoherentLift WP.V5.ReindexedCut
open WP.V5.Local.CoreEndsDictionary (peripheralCuspEquiv peripheralPrimitive)
open WP.V5.Local.BorderedWP.TraceCoordinates (marked_escaping_deck_has_source_cusp_power)
open WP.V5.Local.MarkedReference
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph lift_action)
open WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicModel.FreeLoops

set_option maxHeartbeats 850000 in
-- The SL lift and the physical PSL deck both retain their exact marking.
/-- Primitive circuits outside arbitrary compact sets of the actual target
are the original source peripherals after a single simultaneous relabelling. -/
theorem exists_oriented_marking_matching_escaping_ends
    {n : ℕ} (R : CofiniteSurfaceGroup) (T : SurfaceGroup) (P : PeripheralSystem R.val n)
    (l : SL2Lift (Deck T)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (h : OrbitSurface R.val ≃ₜ OrbitSurface T) (d : Fin n → l.group)
    (hp : ∀ i (a : l.group) (m : ℕ), 2 ≤ m → a ^ m ≠ d i)
    (hDistinct : ∀ i j, i ≠ j →
      ¬ pslConjugateOrInverse (l.equivalence (d i)) (l.equivalence (d j)))
    (hEsc : ∀ (i : Fin n) (K : Set (WP.Geometry.HyperbolicModel.OrbitSurface l.group)),
      IsCompact K → ∃ (x : ℍ) (p : Path x (d i • x)), ∀ t,
        WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (p t) ∉ K) :
    ∃ (F : ℍ ≃ₜ ℍ) (e : Deck R.val ≃* Deck T) (σ : Equiv.Perm (Fin n)),
      IsotopicToIdentity F ∧
      (∀ (a : Deck R.val) z, F ((a : PSL2) • z) = (e a : PSL2) • F z) ∧
      ∀ i, pslConjugateOrInverse (e (P.generator (σ i))) (l.equivalence (d i)) := by
  obtain ⟨F,e,hIso,hF⟩ := exists_oriented_cofinite_reference_marking R T h
  obtain ⟨H,hH⟩ := exists_original_PSL_quotient_homeomorph_of_equivariant R.val T F e hF
  let r := classicalLift (Deck R.val) R.val.property.2
  let : DiscreteTopology r.group := classicalLift_discrete (Deck R.val) R.val.property.2
  let : IsCancelSMul r.group ℍ := classicalLift_free (Deck R.val) R.val.property.2
  let E₀ := liftHomeomorph R.val r
  let E₁ := liftHomeomorph T l
  let H' := E₀.trans (H.trans E₁.symm)
  let e' := (r.equivalence.trans e).trans l.equivalence.symm
  have hH' (z : ℍ) : WP.Geometry.HyperbolicModel.OrbitSurface.projection l.group (F z) =
      H' (WP.Geometry.HyperbolicModel.OrbitSurface.projection r.group z) := by
    apply E₁.injective
    change projection T (F z) = E₁ (E₁.symm (H (projection R.val z)))
    rw [E₁.apply_symm_apply,hH]
  have hE (a : r.group) (z : ℍ) : F (a • z) = e' a • F z := by
    change F ((a : SL(2, ℝ)) • z) = (e' a : SL(2, ℝ)) • F z
    rw [← lift_action R.val r a, ← lift_action T l (e' a)]
    change F ((r.equivalence a : PSL2) • z) =
      (l.equivalence (l.equivalence.symm (e (r.equivalence a))) : PSL2) • F z
    rw [l.equivalence.apply_symm_apply,hF]
  have hOne (i : Fin n) : ∃ j : Fin n,
      pslConjugateOrInverse (e (P.generator j)) (l.equivalence (d i)) := by
    let a := e'.symm (d i)
    have ha : ∀ (b : r.group) (m : ℕ), 2 ≤ m → b ^ m ≠ a := by
      intro b m hm he
      apply hp i (e' b) m hm
      simpa only [a, map_pow, e'.apply_symm_apply] using congrArg e' he
    have haE (z : ℍ) : F (a • z) = d i • F z := by
      rw [hE,e'.apply_symm_apply]
    obtain ⟨c,b,m,hm⟩ := marked_escaping_deck_has_source_cusp_power r.group l.group
      (actual_reference_native_finite_area R r) F H' hH' a (d i) haE (hEsc i)
    let u := (cuspClassPrimitive r.group c).val
    have hPower : a = (MulAut.conj b u) ^ m :=
      hm.trans (map_zpow (MulAut.conj b) u m)
    have hFirst : pslConjugateOrInverse (r.equivalence u) (r.equivalence a) := by
      rcases eq_or_inv_of_primitive_zpow (MulAut.conj b u) a ha m hPower with he | he
      · exact ⟨r.equivalence b, Or.inl (by
          simpa only [MulAut.conj_apply,map_mul,map_inv] using congrArg r.equivalence he)⟩
      · exact ⟨r.equivalence b, Or.inr (by
          simpa only [MulAut.conj_apply,mul_inv_rev,inv_inv,map_mul,map_inv,mul_assoc]
            using congrArg r.equivalence he)⟩
    obtain ⟨j,hj⟩ := (peripheralCuspEquiv R.val r P).surjective c
    have hSame : Quotient.mk (parabolicCuspSetoid r.group) (peripheralPrimitive R.val r P j) =
        Quotient.mk (parabolicCuspSetoid r.group) (cuspClassPrimitive r.group c) :=
      hj.trans (Quotient.out_eq c).symm
    have hLift : r.equivalence (peripheralPrimitive R.val r P j).val = P.generator j :=
      r.equivalence.apply_symm_apply _
    have hRead : e (r.equivalence a) = l.equivalence (d i) := by
      have hx := e'.apply_symm_apply (d i)
      change l.equivalence.symm (e (r.equivalence a)) = d i at hx
      exact (l.equivalence.symm_apply_eq.mp hx)
    obtain ⟨b', hb' | hb'⟩ := (parabolicCuspClass_eq_iff r.group
      (peripheralPrimitive R.val r P j) (cuspClassPrimitive r.group c)).mp hSame
    · have hSecond : pslConjugateOrInverse (P.generator j) (r.equivalence u) :=
        ⟨r.equivalence b',Or.inl (by
          simpa only [u,map_mul,map_inv,hLift] using congrArg r.equivalence hb')⟩
      exact ⟨j,hRead ▸ pslConjugateOrInverse_map e (pslConjugate_trans hSecond hFirst)⟩
    · have hSecond : pslConjugateOrInverse (P.generator j) (r.equivalence u) :=
        ⟨r.equivalence b',Or.inr (by
          simpa only [u,map_mul,map_inv,hLift] using congrArg r.equivalence hb')⟩
      exact ⟨j,hRead ▸ pslConjugateOrInverse_map e (pslConjugate_trans hSecond hFirst)⟩
  choose σ hσ using hOne
  have hi : Injective σ := by
    intro i j he
    by_contra hne
    apply hDistinct i j hne
    have hJ := hσ j
    rw [← he] at hJ
    exact pslConjugate_trans (pslConjugate_symm (hσ i)) hJ
  let S := Equiv.ofBijective σ ⟨hi,Finite.injective_iff_surjective.mp hi⟩
  exact ⟨F,e,S,hIso,hF,hσ⟩

end WP.V5.Local.BorderedSource

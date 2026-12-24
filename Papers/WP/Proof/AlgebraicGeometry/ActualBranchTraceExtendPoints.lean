import Papers.WP.Proof.AlgebraicGeometry.ActualBranchTracePoints
/-! Extending all chosen branches through localization of the base parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Function AlgebraicGeometry CategoryTheory WP.Geometry.Prestable

namespace WP.AlgebraicGeometry.MarkedCurves.BranchTrace

variable {K B C : Type} [Field K] [CommRing B] [CommRing C] [Algebra K B] [Algebra K C]

variable {D E : Type} [CommRing D] [CommRing E] [Algebra K D] [Algebra K E]
    [Algebra D B] [Algebra E C] (i : D →ₐ[K] E)
    (M : Submonoid D) [IsLocalization M B] [IsLocalization (M.map i.toRingHom) C]
    (j : B →ₐ[K] C) (he : ∀ d, j (algebraMap D B d) = algebraMap E C (i d))

variable [IsScalarTower K E C]

include M he in
theorem extend_points {σ : Type} (v : σ → B →ₐ[K] K)
    (w : σ × Bool → E →ₐ[K] K) (hw : Injective w)
    (hf : ∀ p d, w p (i d) = v p.1 (algebraMap D B d)) :
    ∃ u : σ × Bool → C →ₐ[K] K, Injective u ∧ ∀ p b, u p (j b) = v p.1 b := by
  have hu (p) (a : M.map i.toRingHom) : IsUnit ((w p).toRingHom a) := by
    obtain ⟨a,ha⟩ := a
    obtain ⟨s,hs,rfl⟩ := ha
    change IsUnit (w p (i s))
    rw [hf]
    exact (IsLocalization.map_units B (⟨s,hs⟩ : M)).map (v p.1)
  let r := fun p => IsLocalization.lift (S := C) (hu p)
  have hr (p) (e : E) : r p (algebraMap E C e) = w p e :=
    IsLocalization.lift_eq (hu p) e
  let u : σ × Bool → C →ₐ[K] K := fun p => { r p with
    commutes' := fun a => by
      change r p (algebraMap K C a) = _
      rw [IsScalarTower.algebraMap_apply K E C,hr]
      exact (w p).commutes a }
  refine ⟨u,?_,?_⟩
  · intro p q hpq
    apply hw
    exact DFunLike.ext _ _ fun e => (hr p e).symm.trans
      ((DFunLike.congr_fun hpq (algebraMap E C e)).trans (hr q e))
  intro p
  have heq : (u p).toRingHom.comp j.toRingHom = (v p.1).toRingHom := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro d
    change r p (j (algebraMap D B d)) = v p.1 (algebraMap D B d)
    rw [he, hr, hf]
  exact fun b => DFunLike.congr_fun heq b

end WP.AlgebraicGeometry.MarkedCurves.BranchTrace

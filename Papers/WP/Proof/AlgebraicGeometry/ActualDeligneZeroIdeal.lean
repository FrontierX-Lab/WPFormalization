import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePrincipalImage

/-! The closed zero scheme of an arbitrary power section on the actual
overlapping affine frames. Regularity of the equation is not required. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.Geometry.GroundSections WP.AlgebraicGeometry.CurveGenus

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

local notation:max "pt " K:max => Spec (CommRingCat.of K)

open ArbitraryLogarithmic WP.Geometry.Prestable

variable {X Y Z : Scheme.{0}} {ι : Type}
variable {d : ℕ} (O : ι → X.Opens) (u : ∀ i j, Γ(X, O i ⊓ O j))
    (t : actualZariskiLinePowerSections O u d)
    (hA : ∀ i, IsAffineOpen (W O i)) [∀ i, IsAffineHom (W O i).ι]

local notation "res" => openCoefficientRestriction

omit [∀ i, IsAffineHom (W O i).ι] in
theorem local_divides (i j : ι) (V : X.Opens) (h : V ≤ W O j) (k : V ≤ W O i) :
    res h (t.val j) ∣ res k (t.val i) := by
  have e : V ≤ (⊤ : X.Opens) ⊓ (O i ⊓ O j) :=
    le_inf le_top (le_inf (k.trans inf_le_right) (h.trans inf_le_right))
  have he := congrArg (res e) (t.property i j)
  simp only [map_mul, ← RingHom.comp_apply, ← openCoefficientRestriction_trans] at he
  exact dvd_of_mul_left_eq _ he.symm

def zeroIdeal : X.IdealSheafData :=
  ⨅ i, principalImage ⟨W O i,hA i⟩ (t.val i)

variable [Finite ι]

theorem zero_ideal (i : ι) :
    (zeroIdeal O u t hA).ideal ⟨W O i,hA i⟩ = Ideal.span {t.val i} := by
  rw [zeroIdeal, Scheme.IdealSheafData.ideal_iInf, iInf_apply]
  refine le_antisymm ((iInf_le _ i).trans_eq (principal_self _ _)) (le_iInf fun j => ?_)
  rw [Ideal.span_singleton_le_iff_mem, principal_on]
  exact local_divides O u t i j

theorem zero_kernel (i : ι) (b : Γ(X, W O i)) :
    (zeroIdeal O u t hA).subschemeι.app (W O i) b = 0 ↔ t.val i ∣ b := by
  change b ∈ RingHom.ker ((zeroIdeal O u t hA).subschemeι.app
    (⟨W O i,hA i⟩ : X.affineOpens).val).hom ↔ _
  rw [Scheme.IdealSheafData.ker_subschemeι_app _ ⟨W O i,hA i⟩,
    zero_ideal, Ideal.mem_span_singleton]

theorem zero_equation
    (h : ∀ i (U : X.Opens) (e : U ≤ W O i), IsLeftRegular (res e (t.val i))) :
    Equation O u (zeroIdeal O u t hA).subschemeι t :=
  ⟨h, zero_kernel O u t hA⟩

theorem zero_le (hc : ⨆ i, O i = ⊤) (f : Y ⟶ X) [QuasiCompact f] :
    zeroIdeal O u t hA ≤ f.ker ↔ ∀ i, f.app (W O i) (t.val i) = 0 := by
  constructor
  · intro h i
    have hi := h ⟨W O i, hA i⟩
    rw [zero_ideal, Scheme.Hom.ker_apply, Ideal.span_singleton_le_iff_mem] at hi
    exact hi
  · intro h
    apply Scheme.IdealSheafData.le_of_iSup_eq_top (fun i => ⟨W O i,hA i⟩)
    · simpa only [W,top_inf_eq] using hc
    · intro i
      rw [zero_ideal, Scheme.Hom.ker_apply, Ideal.span_singleton_le_iff_mem]
      exact h i

theorem zero_eq_kernel (hc : ⨆ i, O i = ⊤) (f : Y ⟶ X) [QuasiCompact f]
    (he : Equation O u f t) : zeroIdeal O u t hA = f.ker := by
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top (fun i => ⟨W O i,hA i⟩)
  · simpa only [W,top_inf_eq] using hc
  · intro i
    rw [zero_ideal, Scheme.Hom.ker_apply]
    ext b
    rw [Ideal.mem_span_singleton, RingHom.mem_ker]
    exact (he.kernel i b).symm

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Split

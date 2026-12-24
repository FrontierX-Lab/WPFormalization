import Papers.WP.Proof.Geometry.ActualCuspArcWordOrbit
import Mathlib.Algebra.Group.End

/-! Repoint a label-preserving automorphism at the chosen cusp. The
ambiguity of the conjugator is exactly the known peripheral group and
vanishes upon passing to based arc classes. -/

noncomputable section
set_option autoImplicit false

namespace WP.Geometry.HyperbolicGaps

open Function

variable {G : Type*} [Group G] (p : G)

/-- Intrinsic centralizer of the labelled peripheral word. -/
def cyclicCuspCentralizer : Prop := ∀ d : G, d * p = p * d → ∃ n : ℤ, d = p ^ n

def basedCuspAut (a : MulAut G) (d : G) : MulAut G := a.trans (MulAut.conj d⁻¹)

theorem basedCuspAut_apply (a : MulAut G) (d b : G) :
    basedCuspAut a d b = d⁻¹ * a b * d := by
  change d⁻¹ * a b * (d⁻¹)⁻¹ = _
  rw [inv_inv]

theorem basedCuspAut_fixed (a : MulAut G) (d : G) (hd : a p = d * p * d⁻¹) :
    basedCuspAut a d p = p := by
  rw [basedCuspAut_apply, hd]
  group

theorem cuspOrbit_map_eq (f : MulAut G) (hf : f p = p) (x y : G)
    (h : cuspOrbit p x = cuspOrbit p y) : cuspOrbit p (f x) = cuspOrbit p (f y) := by
  obtain ⟨n, rfl⟩ := (cuspOrbit_eq_iff p _ _).mp h
  exact (cuspOrbit_eq_iff p _ _).mpr ⟨n, by
    rw [cuspConjugate, cuspConjugate, map_mul, map_mul, map_inv, map_zpow, hf]⟩

def cuspOrbitMap (f : MulAut G) (hf : f p = p) : CuspOrbit p → CuspOrbit p :=
  Quotient.lift (fun b => cuspOrbit p (f b))
    (fun x y h => cuspOrbit_map_eq p f hf x y (Quotient.sound h))

theorem cuspOrbitMap_mk (f : MulAut G) (hf : f p = p) (b : G) :
    cuspOrbitMap p f hf (cuspOrbit p b) = cuspOrbit p (f b) := rfl

variable (hc : cyclicCuspCentralizer p)

include hc in
theorem basedCuspAut_orbit_eq (a : MulAut G) (d e : G)
    (hd : a p = d * p * d⁻¹) (he : a p = e * p * e⁻¹) (b : G) :
    cuspOrbit p (basedCuspAut a d b) = cuspOrbit p (basedCuspAut a e b) := by
  have h : e⁻¹ * d * p = p * (e⁻¹ * d) := by
    calc
      _ = e⁻¹ * (d * p * d⁻¹) * d := by group
      _ = e⁻¹ * (e * p * e⁻¹) * d := by rw [← hd, he]
      _ = _ := by group
  obtain ⟨n, hn⟩ := hc (e⁻¹ * d) h
  refine (cuspOrbit_eq_iff p _ _).mpr ⟨n, ?_⟩
  rw [cuspConjugate, ← hn, basedCuspAut_apply, basedCuspAut_apply]
  group

variable {K : Type*} [Group K] (A : K →* MulAut G)
  (hA : ∀ k, ∃ d : G, A k p = d * p * d⁻¹)

def repointOrbit (hA : ∀ k, ∃ d : G, A k p = d * p * d⁻¹) (k : K) :
    CuspOrbit p → CuspOrbit p :=
  cuspOrbitMap p (basedCuspAut (A k) (hA k).choose)
    (basedCuspAut_fixed p _ _ (hA k).choose_spec)

include hc hA in
theorem repointOrbit_mk (k : K) (d : G) (hd : A k p = d * p * d⁻¹) (b : G) :
    repointOrbit p A hA k (cuspOrbit p b) = cuspOrbit p (basedCuspAut (A k) d b) :=
  basedCuspAut_orbit_eq p hc (A k) _ d (hA k).choose_spec hd b

include hc hA in
theorem repointOrbit_mul (k l : K) (q : CuspOrbit p) :
    repointOrbit p A hA (k * l) q = repointOrbit p A hA k (repointOrbit p A hA l q) := by
  obtain ⟨d, hd⟩ := hA k
  obtain ⟨e, he⟩ := hA l
  have h : A (k * l) p = A k e * d * p * (A k e * d)⁻¹ := by
    rw [map_mul, MulAut.mul_apply, he, map_mul, map_mul, map_inv, hd]
    group
  induction q using Quotient.inductionOn with
  | _ b =>
    change repointOrbit p A hA (k * l) (cuspOrbit p b) =
      repointOrbit p A hA k (repointOrbit p A hA l (cuspOrbit p b))
    rw [repointOrbit_mk p hc A hA (k * l) _ h b,
      repointOrbit_mk p hc A hA l e he b,
      repointOrbit_mk p hc A hA k d hd (basedCuspAut (A l) e b)]
    apply congrArg (cuspOrbit p)
    simp only [basedCuspAut_apply, map_mul, map_inv, MulAut.mul_apply]
    group

include hc hA in
theorem repointOrbit_inner (k : K) (d : G) (h : A k = MulAut.conj d) (q : CuspOrbit p) :
    repointOrbit p A hA k q = q := by
  have hd : A k p = d * p * d⁻¹ := by rw [h]; rfl
  induction q using Quotient.inductionOn with
  | _ b =>
    change repointOrbit p A hA k (cuspOrbit p b) = cuspOrbit p b
    rw [repointOrbit_mk p hc A hA k d hd, basedCuspAut_apply, h]
    change cuspOrbit p (d⁻¹ * (d * b * d⁻¹) * d) = _
    congr 1
    group

include hc hA in
theorem repointOrbit_one (q : CuspOrbit p) : repointOrbit p A hA 1 q = q :=
  repointOrbit_inner p hc A hA 1 1 (by rw [map_one, map_one]) q

def cuspOrbitRepresentation (hc : cyclicCuspCentralizer p)
    (hA : ∀ k, ∃ d : G, A k p = d * p * d⁻¹) : K →* Equiv.Perm (CuspOrbit p) where
  toFun k :=
    { toFun := repointOrbit p A hA k
      invFun := repointOrbit p A hA k⁻¹
      left_inv := fun q => by
        rw [← repointOrbit_mul p hc A hA, inv_mul_cancel, repointOrbit_one p hc A hA]
      right_inv := fun q => by
        rw [← repointOrbit_mul p hc A hA, mul_inv_cancel, repointOrbit_one p hc A hA] }
  map_one' := Equiv.ext (repointOrbit_one p hc A hA)
  map_mul' k l := Equiv.ext (repointOrbit_mul p hc A hA k l)

end WP.Geometry.HyperbolicGaps

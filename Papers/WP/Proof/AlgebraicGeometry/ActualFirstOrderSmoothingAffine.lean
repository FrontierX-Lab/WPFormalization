import Papers.WP.Proof.AlgebraicGeometry.ActualFirstOrderSmoothingQuotient

/-! First-order smoothing with a prescribed singular point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open TensorProduct Module
open scoped TensorProduct

namespace WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

variable {A B E D P K : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing E]
    [CommRing P] [Field K]

variable [IsLocalRing A] [IsArtinianRing A] [Algebra A B]
    [Algebra A D] [Module.Flat A D]
local notation "m" => IsLocalRing.maximalIdeal A

/-- A pointed étale chart carrying an actual flat lift with equation x·y = e. -/
def Node (e : A) (b : B →+* K) : Prop :=
  ∃ (D E : Type) (_ : CommRing D) (_ : CommRing E) (_ : Algebra A D)
    (_ : Module.Flat A D) (j : B →+* E) (r : D →+* E) (v : E →+* K),
    j.Etale ∧ Function.Surjective r ∧ (∀ a, r (algebraMap A D a) = j (algebraMap A B a)) ∧
    (∀ d, r d = 0 ↔ algebraMap A D e ∣ d) ∧ (∀ a, v (j a) = b a) ∧
    ∃ x y, v (r x) = 0 ∧ v (r y) = 0 ∧ x * y = algebraMap A D e

variable (e : A) (he : e ≠ 0) (hm : e ∈ IsLocalRing.maximalIdeal A)
    (hk : ∀ a ∈ IsLocalRing.maximalIdeal A, a * e = 0)
local notation "R" => A ⧸ Ideal.span (singleton e : Set A)

include he hk in
theorem functional [Algebra.FiniteType A B]
    (hs : ∀ a ∈ m, algebraMap A B a = 0) (h : LocalLifts e B)
    {ι : Type} [Finite ι] (p : MvPolynomial ι A →ₐ[A] B)
    (hJ : algebraMap A (MvPolynomial ι A) e ∈ RingHom.ker p) :
    letI := p.toRingHom.toAlgebra
    ∃ d : ↥(RingHom.ker p) →ₗ[MvPolynomial ι A] B,
      d ⟨algebraMap A (MvPolynomial ι A) e,hJ⟩ = 1 := by
  let _ := p.toRingHom.toAlgebra
  obtain ⟨d,hd⟩ := global_functional e he hk h p hJ
  let N := Ideal.map (algebraMap A B) (m)
  let P := MvPolynomial ι A
  let l := Ideal.Quotient.liftₐ N (AlgHom.id P B)
    (show N ≤ RingHom.ker (AlgHom.id P B) from
      Ideal.map_le_iff_le_comap.mpr (fun a ha => hs a ha))
  exact ⟨l.toLinearMap.comp d, (congrArg l hd).trans (map_one _)⟩

include he hm hk in
theorem affine [Algebra R B] [IsScalarTower A R B]
    [Module.Flat R B] [Algebra.FiniteType R B]
    (σ : K →+* A) (ρ : A →+* K) (hρ : ρ.comp σ = RingHom.id K)
    (hρ' : RingHom.ker ρ = m)
    (hI : m = Ideal.span ({e} : Set A))
    (b : B →+* K) (hb : ∀ z, b (algebraMap A B z) = ρ z)
    (h : LocalLifts e B) (hn : Node e b) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra A C) (_ : Module.Flat A C)
      (_ : Algebra.FiniteType A C) (g : C →ₐ[A] B), Function.Surjective g ∧
      (∀ u, g u = 0 ↔ u ∈ (Ideal.span ({e} : Set A)).map (algebraMap A C)) ∧
      ¬ ∃ t : C →ₐ[A] A, ∀ c, ρ (t c) = b (g c) := by
  obtain ⟨D',E',_,_,_,_,j,r,v,hj,hr,hc,hker,hv,x,y,hx,hy,hxy⟩ := hn
  have hs (a : A) (ha : a ∈ m) : algebraMap A B a = 0 := by
    rw [IsScalarTower.algebraMap_apply A R B]
    change algebraMap R B (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hI ▸ ha),map_zero]
  let _ : Algebra.FiniteType A B := Algebra.FiniteType.trans (S := R)
    (inferInstanceAs (Algebra.FiniteType A R)) (inferInstanceAs (Algebra.FiniteType R B))
  let _ : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
  obtain ⟨n,p,hp⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  let P := MvPolynomial (Fin n) A
  let _ := p.toRingHom.toAlgebra
  let _ := j.toAlgebra
  let _ : Algebra P E' := Algebra.compHom E' (algebraMap P B)
  let _ : IsScalarTower P B E' := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra.Etale B E' := RingHom.etale_algebraMap.mp hj
  have hJ : algebraMap A P e ∈ RingHom.ker p := by rw [RingHom.mem_ker,p.commutes,hs e hm]
  obtain ⟨w,hw⟩ := functional e he hk hs h p hJ
  choose u hu using fun i => hr (j (p (MvPolynomial.X i)))
  let l : P →ₐ[A] D' := MvPolynomial.aeval u
  have hl : r.comp l.toRingHom = j.comp p.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro z
      change r (l (algebraMap A P z)) = j (p (algebraMap A P z))
      rw [l.commutes,p.commutes,hc]
    intro z
    change r (MvPolynomial.aeval u (MvPolynomial.X z)) = j (p _)
    rw [MvPolynomial.aeval_X,hu]
  have hl' (a : P) : r (l a) = j (p a) := DFunLike.congr_fun hl a
  have ha (a : A) (h : a ∈ m) : r (algebraMap A D' a) = 0 := by rw [hc,hs _ h,map_zero]
  obtain ⟨d,hd,hd'⟩ := local_relation e he hk _ hJ l r ha hl' (by
    intro a h
    rw [Ideal.map_span,Set.image_singleton,Ideal.mem_span_singleton,← hker,hl',
      RingHom.mem_ker.mp h,map_zero])
  let _ : Module.Finite P ↥(RingHom.ker p) := .of_fg (IsNoetherian.noetherian _)
  have hv' : Function.Surjective (v.comp j) := fun z =>
    ⟨algebraMap A B (σ z), by rw [RingHom.comp_apply,hv,hb]; exact DFunLike.congr_fun hρ _⟩
  obtain ⟨a,ha',ha''⟩ := descend_value v hv' _ d hd w hw
  obtain ⟨C,_,_,_,_,g,t,hg,hg',ht,ht'⟩ := lift_relation e hm hk p hp hJ a ha'
  refine ⟨C, inferInstance, inferInstance,inferInstance,inferInstance,g,hg,hg',?_⟩
  rintro ⟨u,hu⟩
  apply incompatible e he hk σ ρ hρ hρ' p.toRingHom hp j hj r hr v
    (fun z => by rw [hc,hv,hb]) ha hker hx hy hxy l hl' (u.comp t)
  · intro z
    change ρ (u (t z)) = v (j (p z))
    rw [hu,ht,hv]
  intro z hz
  let Z : RingHom.ker p := ⟨z,hz⟩
  obtain ⟨a',ha₁,ha₂⟩ := hd' Z
  obtain ⟨c,hc₁,hc₂⟩ := ht' Z
  refine ⟨a' - algebraMap A D' (u c),?_,?_⟩
  · change l Z - algebraMap A D' (u (t Z)) = _
    rw [ha₁,← hc₂,Algebra.smul_def,map_mul, u.commutes,map_mul,mul_sub]
    rfl
  rw [map_sub,map_sub,ha₂,hc,hv,hb,hu,hc₁,sub_eq_zero]
  exact (ha'' Z).symm.trans (hv _)

end WP.AlgebraicGeometry.MarkedCurves.SocleLift.Smoothing

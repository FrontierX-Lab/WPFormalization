import Papers.WP.Proof.AlgebraicGeometry.ActualAugmentedPoleBasis

/-! Exactness of the original cochain maps after adjoining a finite family of poles. -/

noncomputable section
set_option autoImplicit false

namespace WP.AlgebraicGeometry

variable {K M N L V : Type} [Field K] [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup L] [AddCommGroup V] [Module K M] [Module K N] [Module K L] [Module K V]

/-- Evaluation at one test point kills the ambiguity by a constant function. -/
theorem actualNormalizedRegularCochain_injective
    (i : K →ₗ[K] M) (d : M →ₗ[K] N) (e : M →ₗ[K] K)
    (hi : Function.Exact i d) (he : ∀ k, e (i k) = k) :
    Function.Injective (d.prod e) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  have hdx : d x = 0 := congrArg Prod.fst hx
  have hex : e x = 0 := congrArg Prod.snd hx
  obtain ⟨a, rfl⟩ := (hi x).mp hdx
  rw [he] at hex
  rw [hex, map_zero]

/-- Independent cohomology classes on the special fibre give precisely the injective
normalized differential needed for the propagation to prime fibres. -/
theorem actualNormalizedPoleCochain_injective_of_independent
    (i : K →ₗ[K] M) (d : M →ₗ[K] N) (p : N →ₗ[K] L) (c : V →ₗ[K] N) (e : M →ₗ[K] K)
    (hd : ∀ x, d x ∈ LinearMap.ker p) (hc : ∀ v, c v ∈ LinearMap.ker p)
    (hi : Function.Exact i d) (he : ∀ k, e (i k) = k)
    (hind : Function.Injective ((LinearMap.range (d.codRestrict (LinearMap.ker p) hd)).mkQ.comp
      (c.codRestrict (LinearMap.ker p) hc))) :
    Function.Injective ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K))) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x, v⟩ hx
  have hx₁ : d x + c v = 0 := congrArg Prod.fst hx
  have hx₂ : e x + 0 = 0 := congrArg Prod.snd hx
  let D := d.codRestrict (LinearMap.ker p) hd
  let A := c.codRestrict (LinearMap.ker p) hc
  have hv : A v ∈ LinearMap.range D := by
    refine ⟨-x, Subtype.ext ?_⟩
    change d (-x) = c v
    rw [map_neg, eq_neg_of_add_eq_zero_left hx₁, neg_neg]
  have hv0 : v = 0 := hind (((Submodule.Quotient.mk_eq_zero _).mpr hv).trans (map_zero _).symm)
  rw [hv0, map_zero, add_zero] at hx₁
  rw [add_zero] at hx₂
  have hx0 : (d.prod e) x = 0 := Prod.ext hx₁ hx₂
  have hreg := actualNormalizedRegularCochain_injective i d e hi he
  exact Prod.ext (hreg (hx0.trans (map_zero _).symm)) hv0

/-- The normalized injection, the original constants, and the first cohomological
dimension give both exactness statements in the untruncated cochain spaces. -/
theorem actualFinitePoleCochainAugmentation_exact
    (i : K →ₗ[K] M) (d : M →ₗ[K] N) (p : N →ₗ[K] L) (c : V →ₗ[K] N) (e : M →ₗ[K] K)
    (hd : ∀ x, d x ∈ LinearMap.ker p) (hc : ∀ v, c v ∈ LinearMap.ker p)
    [FiniteDimensional K V]
    [FiniteDimensional K (LinearMap.ker p ⧸ LinearMap.range (d.codRestrict (LinearMap.ker p) hd))]
    (hdim : Module.finrank K V = Module.finrank K
      (LinearMap.ker p ⧸ LinearMap.range (d.codRestrict (LinearMap.ker p) hd)))
    (hi : Function.Exact i d) (he : ∀ k, e (i k) = k)
    (h : Function.Injective ((d.prod e).coprod (c.prod (0 : V →ₗ[K] K)))) :
    Function.Injective (i.prod (0 : K →ₗ[K] V)) ∧
      Function.Exact (i.prod (0 : K →ₗ[K] V)) (d.coprod c) ∧ Function.Exact (d.coprod c) p := by
  let D := d.codRestrict (LinearMap.ker p) hd
  let A := c.codRestrict (LinearMap.ker p) hc
  have hexact : Function.Exact i D := by
    intro x
    refine Iff.trans ?_ (hi x)
    exact ⟨fun hx => congrArg Subtype.val hx, fun hx => Subtype.ext hx⟩
  have hinj : Function.Injective ((D.prod e).coprod (A.prod (0 : V →ₗ[K] K))) := by
    intro a b hab
    apply h
    exact congrArg (fun t : (LinearMap.ker p) × K => (t.1.val, t.2)) hab
  obtain ⟨hincl, hmiddle, hcycle⟩ :=
    actualFinitePoleAugmentation_exact i D A e hdim hexact he hinj
  refine ⟨hincl, ?_, ?_⟩
  · intro x
    refine Iff.trans ?_ (hmiddle x)
    exact ⟨fun hx => Subtype.ext hx, fun hx => congrArg Subtype.val hx⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨y, hy⟩ := hcycle ⟨z, hz⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact ((D.coprod A) y).property

end WP.AlgebraicGeometry

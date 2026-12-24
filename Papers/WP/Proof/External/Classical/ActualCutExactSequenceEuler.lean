import Papers.WP.Proof.External.Classical.ActualSurfaceIndexFromPointCuts

/-!
# Euler differences from exact restriction sequences

The point term is the coordinate algebra of the actual finite cut. The two
connecting maps of the surface restriction sequence are kept, so the proof
uses no vanishing of the intermediate cohomology groups.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory
open WP.AlgebraicGeometry

namespace WP.NefFoundations

variable {K : Type} [Field K] {T : Scheme.{0}} {p : T ⟶ Spec (CommRingCat.of K)}

/-- Functions on the point scheme with the ground action induced by its
structure morphism. -/
def SurfacePointCut.functions (C : SurfacePointCut p) : ModuleCat.{0} K := by
  let R := Γ(C.terminal, ⊤)
  let r : CommRingCat.of K ⟶ R :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ (C.i ≫ p).appTop
  letI : Algebra K R := r.hom.toAlgebra
  exact ModuleCat.of K R

theorem SurfacePointCut.functions_finite_rank (C : SurfacePointCut p) :
    Module.Finite K C.functions ∧ Module.finrank K C.functions = C.rank := by
  let f := C.i ≫ p
  let : IsFinite f := C.finite
  let : IsAffine C.terminal := isAffine_of_isAffineHom f
  let R := Γ(C.terminal, ⊤)
  let r : CommRingCat.of K ⟶ R := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop
  let : Algebra K R := r.hom.toAlgebra
  have hr : r.hom.Finite := f.finite_appTop.comp
    (.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).inv).surjective)
  let : Module.Finite K R := hr
  refine ⟨this, ?_⟩
  let q := actualAffineFieldMap K R
  have hq : C.terminal.isoSpec.inv ≫ f = q := by
    rw [← Scheme.isoSpec_inv_naturality f, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
    rfl
  have hqrank : q.finrank default = Module.finrank K R := by
    change (Spec.map (CommRingCat.ofHom (algebraMap K R))).finrank _ = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap, Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← hq, Scheme.Hom.finrank_comp_left_of_isIso] at hqrank
  exact hqrank.symm

/-- Cohomology terms in degrees zero and one for a twisted curve. -/
structure CurveTerms (K : Type) [Field K] where
  H₀ : ModuleCat.{0} K
  H₁ : ModuleCat.{0} K
  finite₀ : Module.Finite K H₀
  finite₁ : Module.Finite K H₁

/-- All three cohomology terms on the surface. -/
structure SurfaceTerms (K : Type) [Field K] where
  H₀ : ModuleCat.{0} K
  H₁ : ModuleCat.{0} K
  H₂ : ModuleCat.{0} K
  finite₀ : Module.Finite K H₀
  finite₁ : Module.Finite K H₁
  finite₂ : Module.Finite K H₂

def CurveTerms.euler (A : CurveTerms K) : ℝ :=
  (Module.finrank K A.H₀ : ℝ) - Module.finrank K A.H₁

def SurfaceTerms.euler (A : SurfaceTerms K) : ℝ :=
  (Module.finrank K A.H₀ : ℝ) - Module.finrank K A.H₁ + Module.finrank K A.H₂

/-- A cohomology sequence of a curve cut, after trivializing the line
bundle over the finite point scheme. -/
def CurveCutExact (A B : CurveTerms K) (C : SurfacePointCut p) : Prop :=
  ∃ (i : A.H₀ →ₗ[K] B.H₀) (r : B.H₀ →ₗ[K] C.functions)
    (δ : C.functions →ₗ[K] A.H₁) (j : A.H₁ →ₗ[K] B.H₁),
    Function.Injective i ∧ Function.Exact i r ∧ Function.Exact r δ ∧
    Function.Exact δ j ∧ Function.Surjective j

/-- Long exact sequence of a surface restriction to a curve. -/
def SurfaceCutExact (A B : SurfaceTerms K) (C : CurveTerms K) : Prop :=
  ∃ (i : A.H₀ →ₗ[K] B.H₀) (r : B.H₀ →ₗ[K] C.H₀)
    (δ : C.H₀ →ₗ[K] A.H₁) (j : A.H₁ →ₗ[K] B.H₁) (s : B.H₁ →ₗ[K] C.H₁)
    (ε : C.H₁ →ₗ[K] A.H₂) (k : A.H₂ →ₗ[K] B.H₂),
    Function.Injective i ∧ Function.Exact i r ∧ Function.Exact r δ ∧
    Function.Exact δ j ∧ Function.Exact j s ∧ Function.Exact s ε ∧
    Function.Exact ε k ∧ Function.Surjective k

private theorem exact_rank {A B C : ModuleCat.{0} K} (hb : Module.Finite K B)
    {f : A →ₗ[K] B} {g : B →ₗ[K] C} (h : Function.Exact f g) :
    (Module.finrank K g.range : ℝ) + Module.finrank K f.range = Module.finrank K B := by
  have e := g.finrank_range_add_finrank_ker
  rw [h.linearMap_ker_eq] at e
  exact_mod_cast e

/-- The point contribution is its actual scheme rank, with multiplicity. -/
theorem CurveCutExact.euler {A B : CurveTerms K} {C : SurfacePointCut p}
    (h : CurveCutExact A B C) : B.euler = A.euler + C.rank := by
  obtain ⟨i, r, δ, j, hi, hr, hδ, hj, hs⟩ := h
  have ha := exact_rank B.finite₀ hr
  have hb := exact_rank C.functions_finite_rank.1 hδ
  have hc := exact_rank A.finite₁ hj
  rw [LinearMap.finrank_range_of_inj hi] at ha
  rw [C.functions_finite_rank.2] at hb
  rw [LinearMap.range_eq_top.mpr hs, finrank_top] at hc
  unfold CurveTerms.euler
  linarith only [ha, hb, hc]

/-- Additivity on a surface, allowing both connecting maps to be nonzero. -/
theorem SurfaceCutExact.euler {A B : SurfaceTerms K} {C : CurveTerms K}
    (h : SurfaceCutExact A B C) : B.euler = A.euler + C.euler := by
  obtain ⟨i, r, δ, j, s, ε, k, hi, hr, hδ, hj, hs, hε, hk, ht⟩ := h
  have h₀ := exact_rank B.finite₀ hr
  have h₁ := exact_rank C.finite₀ hδ
  have h₂ := exact_rank A.finite₁ hj
  have h₃ := exact_rank B.finite₁ hs
  have h₄ := exact_rank C.finite₁ hε
  have h₅ := exact_rank A.finite₂ hk
  rw [LinearMap.finrank_range_of_inj hi] at h₀
  rw [LinearMap.range_eq_top.mpr ht, finrank_top] at h₅
  unfold SurfaceTerms.euler CurveTerms.euler
  linarith only [h₀, h₁, h₂, h₃, h₄, h₅]

end WP.NefFoundations

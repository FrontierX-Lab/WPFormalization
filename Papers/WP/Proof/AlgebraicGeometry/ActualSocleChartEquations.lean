import Papers.WP.Proof.AlgebraicGeometry.ActualSocleTestAlgebras

/-! Affine chart coordinates and equations of the original closed conic. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.MarkedCurves

namespace WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

open SocleCover
open WP.Geometry WP.Geometry.NodeAlgebra WP.Geometry.ProjectiveZeroFiber
open WP.Geometry.ProjectiveSmoothing WP.Geometry.ProjectiveSmoothingSections
open WP.Geometry.ProjectiveMarkedSmoothing
open scoped WP.Geometry.ProjectiveZeroFiber WP.Geometry.ProjectiveSmoothing

variable {X X₀ T S : Scheme.{0}} {A B : Type} [CommRing A] [CommRing B]
local notation "SB" => Spec (CommRingCat.of B)
local notation "SA" => Spec (CommRingCat.of A)

variable [Algebra A B]

local notation "ι" => algebraMap A B
variable {e : A} {x y : B}
local notation "δ" => ι e
local notation "P" => Polynomial (Polynomial ℂ)
local notation "L" => Spec (CommRingCat.of P)

variable {H D : Type} [CommRing H] [CommRing D] [Algebra A H] [Algebra A D]
local notation "κ" => algebraMap A D
local notation "η" => algebraMap A H

local notation "Q" => ProjectiveSmoothing.structureMorphism ℂ
local notation "Z" => familyZEmbedding ℂ
local notation "W" => familyInfinityEmbedding ℂ
local notation "SC" => Spec (CommRingCat.of (closed e))
local notation "SCB" => Spec (CommRingCat.of (closed δ))
local notation "SD" => Spec (CommRingCat.of D)

variable (σ : ℂ →+* A) {t : A}

def OnCut (e : A) (k : X₀ ⟶ X) (f : X₀ ⟶ T) (a : SB ⟶ X) (z : SB ⟶ T) : Prop :=
  ∃ u : Spec (CommRingCat.of (closed (ι e))) ⟶ X₀,
    cut (ι e) ≫ a = u ≫ k ∧ cut (ι e) ≫ z = u ≫ f

theorem OnCut.restrict {k : X₀ ⟶ X} {f : X₀ ⟶ T} {a : SB ⟶ X} {z : SB ⟶ T}
    (h : OnCut e k f a z) (i : B →ₐ[A] H) :
    OnCut e k f (test i ≫ a) (test i ≫ z) := by
  have hi : test i ≫ Spec.algebraMap A B = Spec.algebraMap A H := by
    rw [test, Spec.algebraMap, Spec.algebraMap, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext i.commutes))
  have he : (cut (η e) ≫ test i) ≫ Spec.algebraMap A B = cutProjection H e ≫ cut e := by
    rw [Category.assoc, hi, (cut_square H e).w]
  let v := (cut_square B e).lift _ _ he
  have hv : v ≫ cut δ = cut (η e) ≫ test i := (cut_square B e).lift_fst _ _ _
  obtain ⟨u, ha, hz⟩ := h
  refine ⟨v ≫ u, ?_, ?_⟩
  · rw [← Category.assoc, ← hv, Category.assoc, ha, Category.assoc]
  rw [← Category.assoc, ← hv, Category.assoc, hz, Category.assoc]

theorem OnCut.eq {k : X₀ ⟶ X} [Mono k] {f : X₀ ⟶ T} {a b : SB ⟶ X} {z w : SB ⟶ T}
    (h : OnCut e k f a z) (h' : OnCut e k f b w) (hab : a = b) :
    cut δ ≫ z = cut δ ≫ w := by
  obtain ⟨u, ha, hz⟩ := h
  obtain ⟨v, hb, hw⟩ := h'
  have he : u = v := (cancel_mono k).mp (by rw [← ha, ← hb, hab])
  rw [hz, hw, he]

theorem center_cut (x y : B) :
    cut δ ≫ centerMap σ x y = centerMap σ (reduce δ x) (reduce δ y) := by
  rw [centerMap, cut, node_restrict]
  rfl

theorem infinity_cut (b : Bool) (t : A) (p : B) :
    cut δ ≫ infinityMap σ b t p = infinityMap σ b t (reduce δ p) := by
  rw [infinityMap, cut, infinity_restrict]
  rfl

variable {k : X₀ ⟶ X} [Mono k] {f : X₀ ⟶ totalScheme ℂ} {a : Spec (CommRingCat.of B) ⟶ X}
  {d : Spec (CommRingCat.of D) ⟶ X}

theorem overlap_equation (i : B →ₐ[A] H) (j : D →ₐ[A] H) (b : Bool) {p : D}
    (ha : OnCut e k f a (centerMap σ x y)) (hd : OnCut e k f d (infinityMap σ b t p))
    (h : test i ≫ a = test j ≫ d) (hxy : δ ∣ x * y - ι t) :
    η e ∣ (if b then i y else i x) * j p - 1 := by
  have he := (ha.restrict i).eq (hd.restrict j) h
  rw [center_pull, outer_pull, center_cut, infinity_cut] at he
  have hr : reduce (η e) (i x) * reduce (η e) (i y) = algebraMap A (closed (η e)) t := by
    change _ = reduce (η e) (η t)
    rw [← map_mul, ← map_mul, ← i.commutes t]
    apply reduce_eq.mpr
    rw [← map_sub, ← i.commutes]
    exact map_dvd i hxy
  have hv := (glue_rule _ _ _ _ b _ hr).mp he
  rw [← reduce_eq, map_mul, map_one, apply_ite (reduce (η e))]
  exact hv

theorem moving_equation (s : B →ₐ[A] A) (b : Bool)
    (ha : OnCut e k f a (centerMap σ x y))
    (hs : OnCut e k f (test s ≫ a) (parameterPoint σ t ≫ movingSection ℂ b)) :
    e ∣ (if b then s x else s y) - 1 := by
  have he := (ha.restrict s).eq hs rfl
  rw [center_pull, parameterPoint, moving_value] at he
  change cut e ≫ centerMap σ (s x) (s y) = cut e ≫ centerMap σ
    (if b then 1 else t) (if b then t else 1) at he
  erw [center_cut (B := A) (e := e) σ, center_cut (B := A) (e := e) σ,
    centerMap, centerMap, node_injective.eq_iff] at he
  rw [← reduce_eq]
  cases b
  · exact (pair_y _ _ _).symm.trans ((RingHom.congr_fun he _).trans (pair_y _ _ _))
  exact (pair_x _ _ _).symm.trans ((RingHom.congr_fun he _).trans (pair_x _ _ _))

theorem infinity_equation (v : D →ₐ[A] A) (b : Bool) {p : D}
    (hd : OnCut e k f d (infinityMap σ b t p))
    (hv : OnCut e k f (test v ≫ d) (parameterPoint σ t ≫ infinitySection ℂ b)) :
    e ∣ v p := by
  have he := (hd.restrict v).eq hv rfl
  rw [outer_pull, parameterPoint, infinity_value] at he
  change cut e ≫ infinityMap σ b t (v p) = cut e ≫ infinityMap σ b t (0 : A) at he
  erw [infinity_cut (B := A) (e := e) σ, infinity_cut (B := A) (e := e) σ,
    infinityMap, infinityMap,
    (infinity_injective b).eq_iff] at he
  rw [← reduce_eq_zero, ← map_zero (reduce e)]
  exact (pair_y _ _ _).symm.trans ((RingHom.congr_fun he _).trans (pair_y _ _ _))

end WP.AlgebraicGeometry.MarkedCurves.FourChart.LocalNode

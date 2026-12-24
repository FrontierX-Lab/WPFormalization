import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetAxisCotangent
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetDerivativeIntrinsic

/-! The normal derivative of the explicit tail chart is its smoothing parameter. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

open WP.Geometry.Prestable WP.Geometry.Cohomology Pieces StableMarkedFamilyOver
open Clutch.Contract Filter
open scoped _root_.Topology ContDiff
local notation "k" => Spec (CommRingCat.of ℂ)

variable {g n d e : ℕ} {ι κ : Type} {Y : ι → Family g n} {Z : κ → Family g (n + 1)}

namespace Fibre

open Tail SepTree.Cutting

namespace Vertical

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open StableReal.OneMarked SepTree SepTree.AxisChart
local notation:max "aff " R:max => Spec (CommRingCat.of R)

open WP.AlgebraicGeometry.UniversalSmoothing WP.Geometry Polynomial
open WP.Geometry.ModuleHomSheaf.UnitPullback

local notation "P" => Scheme.Modules.pullback

theorem zero_of_scaled {A T : Scheme.{0}} {M N : A.Modules}
    (c : M ⟶ N) (r : unit A ⟶ M) (s : unit A ⟶ N) (m : N ⟶ unit A) (δ : Γ(A, ⊤))
    (he : r ≫ c = Scalars.multiply A δ ≫ s) (hm : s ≫ m = 𝟙 _)
    (x : T ⟶ A) (h : (P x).map c = 0) : x.appTop δ = 0 := by
  have hz : (P x).map (Scalars.multiply A δ) = 0 := by
    have hs : r ≫ c ≫ m = Scalars.multiply A δ := by
      rw [← Category.assoc,he,Category.assoc,hm,Category.comp_id]
    rw [← hs,Functor.map_comp,Functor.map_comp,h,CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero]
  rw [← scalar_coefficient δ,← unitCoefficient_pullback,hz,
    CategoryTheory.Limits.zero_comp,CategoryTheory.Limits.comp_zero]
  simp [unitCoefficient]

variable {R : Type} [CommRing R] [Algebra ℂ R] (d : R)

abbrev scaleMap := ConicContraction.tailX ℂ R (parameter d)

theorem scale_zero : value (0 : R) ≫ scaleMap d = 𝟙 _ ≫ value (0 : R) := by
  rw [scaleMap,scale,mul_zero,Category.id_comp]

theorem scaled_equation {S : Type} [CommRing S] (l : S) (f : S[X] →ₐ[S] S[X])
    (hf : f Polynomial.X = C l * Polynomial.X)
    (he : sectionMap (aug S) ≫ Spec.map (CommRingCat.ofHom f.toRingHom) =
      𝟙 _ ≫ sectionMap (aug S))
    (T : Scheme.{0}) (x : T ⟶ aff S)
    (h : (P x).map (conormalMap (sectionMap (aug S)) (sectionMap (aug S))
      (Spec.map (CommRingCat.ofHom f.toRingHom)) (𝟙 _) he) = 0) :
    x.appTop ((Scheme.ΓSpecIso (CommRingCat.of S)).inv l) = 0 := by
  let e := aug S
  let v := coord S
  let s := sectionImage (sectionMap e) (generator e v)
  obtain ⟨m,hm⟩ := axis_split S
  let δ := (Scheme.ΓSpecIso (CommRingCat.of S)).inv l
  let c := conormalMap (sectionMap e) (sectionMap e) (Spec.map (CommRingCat.ofHom f.toRingHom))
    (𝟙 _) he
  have hs := affine_frame_scaled e e v v s s rfl rfl f.toRingHom (𝟙 _) he l hf
  exact zero_of_scaled c (sectionImage (𝟙 _) s) s m δ hs hm x h

end Vertical

end Fibre

end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPThickIdeal

/-! Conormal base change on a section that is only defined near the chosen mark. -/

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

open Tail SepTree.Cutting Metric

variable {P : Pieces Y d} {j : Index Y} {x : Model d}
    (hx : x ∈ (P j).coordinates.domain)

namespace MarkDisk

local notation "pr" => PointedPrestableFamily.projection
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "mark" => PointedPrestableFamily.marks
  (StableMarkedCurveFamily.prestable (StableMarkedFamilyOver.family (P.family j)))
local notation "coords" => FramedChart.coordinates (P j)
local notation "base" => StableMarkedFamilyOver.family (P.family j)


open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open Deligne Deligne.Sections

variable {X B M : Scheme.{0}} (σ : B ⟶ X) (π : X ⟶ B) (hσ : σ ≫ π = 𝟙 _)
    (u : M ⟶ X) [IsOpenImmersion u] (w : Γ(M, ⊤))

local notation "ε" => actualMarkedOpenEvaluation

open Opposite WP.Geometry.IntrinsicConormalMatching.Coherence
open WP.Geometry.ModuleHomSheaf.Pullback WP.Geometry.ModuleHomSheaf.UnitPullback

theorem send_frame {A : X.Modules} {N : B.Modules}
    (f : B ⟶ X) (a : (Scheme.Modules.pullback f).obj A ⟶ N) (r : unit X ≅ A)
    {U : X.Opens} {T : B.Opens} (h : T ≤ f ⁻¹ᵁ U) (s : Γ(A, U)) :
    send f a h s = ((framePullback f r).hom ≫ a).app T
      (f.appLE U T h (r.inv.app U s)) := by
  let E := Scheme.Modules.pullbackPushforwardAdjunction f
  let m := (framePullback f r).hom ≫ a
  have ha := unitAdjunction_coefficient f N (E.homEquiv _ _ ((Scheme.Modules.pullback f).map
    r.hom ≫ a))
  rw [Equiv.symm_apply_apply, CategoryTheory.Adjunction.homEquiv_naturality_left,
    ← Category.assoc] at ha
  have hv : (E.homEquiv _ _ a).app U s = m.app (f ⁻¹ᵁ U) (f.app U (r.inv.app U s)) := by
    have ht := congrArg (fun b : unit X ⟶ (Scheme.Modules.pushforward f).obj N =>
      b.app U (r.inv.app U s)) ha
    have he : r.hom.app U (r.inv.app U s) = s := by
      rw [← schemeHom_comp_apply,r.inv_hom_id]
      rfl
    rw [schemeHom_comp_apply, schemeHom_comp_apply, he] at ht
    exact ht.symm
  unfold send
  rw [hv]
  exact (PresheafOfModules.naturality_apply m.val (homOfLE h).op
    (f.app U (r.inv.app U s))).symm

theorem conormal_restrict {T Y : Scheme.{0}} (τ : T ⟶ Y)
    (f : Y ⟶ X) (t : T ⟶ B) (e₀ : τ ≫ f = t ≫ σ)
    {U : X.Opens} {L : B.Opens} {W : T.Opens} {V : Y.Opens}
    (l : V ≤ f ⁻¹ᵁ U) (v : Γ(ideal σ, U))
    (hi : L ≤ σ ⁻¹ᵁ U) (ht : W ≤ t ⁻¹ᵁ L) (hj : W ≤ τ ⁻¹ᵁ V) :
    send t (conormalMap σ τ f t e₀) ht (send σ (𝟙 _) hi v) =
      send τ (𝟙 _) hj (send f (WP.Geometry.SectionConormal.Comparison.beta σ τ f t e₀) l v) := by
  rw [send_comp, send_comp]
  apply Sections.congr _ _ e₀.symm
  unfold Sections.compose conormalMap
  rw [CategoryTheory.Functor.map_id]
  let c := (Scheme.Modules.pullbackComp t σ).app (ideal σ)
  let d := (Scheme.Modules.pullbackComp τ f).app (ideal σ)
  let r := (Scheme.Modules.pullbackCongr e₀.symm).app (ideal σ)
  let w := (Scheme.Modules.pullback τ).map (WP.Geometry.SectionConormal.Comparison.beta σ τ f t e₀)
  change c.inv ≫ 𝟙 _ ≫ c.hom ≫ r.hom ≫ d.inv ≫ w = r.hom ≫ d.inv ≫ w ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id, Iso.inv_hom_id_assoc]

end MarkDisk

end Fibre
end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

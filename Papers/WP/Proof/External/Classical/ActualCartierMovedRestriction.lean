import Papers.WP.Proof.External.Classical.ActualFiniteCutSectionEstimate

/-! A moved Cartier member is nonzero on its curve and vanishes at the cut. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus WP.Geometry.SectionConormal
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts


open WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.SectionConormal.Comparison

variable {T Y : Scheme.{0}} (b : Y ⟶ T) (L : T.Modules) {ι : Type}
    (O : ι → T.Opens) (hO : iSup O = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (T.ringCatSheaf.over (O i)))

local notation "G" => Scheme.Modules.pushforward b
local notation "P" => Scheme.Modules.pullback b
local notation "N" => lineStep L
local notation "ρ" => WP.Geometry.SectionConormal.evaluation b

private theorem mono_not_zero [IsIntegral Y] (M : Y.Modules) (s : M ⟶ unit Y) [Mono s]
    (U : Y.Opens) [Nonempty U]
    (e : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U)) : s ≠ 0 := by
  let z := (actualOpenFrameSections e le_rfl).symm 1
  have hz : z ≠ 0 :=
    (map_ne_zero_iff _ (actualOpenFrameSections e le_rfl).symm.injective).mpr one_ne_zero
  have hi : Function.Injective (Scheme.Modules.Hom.app s U) :=
    app_injective ((SheafOfModules.toSheaf Y.ringCatSheaf).map s) U
  intro he
  apply hz
  apply hi
  rw [map_zero, he]
  rfl

include hO F in
/-- The pullback comparison identifies the adjoint of the restricted
equation with an invertible module mapping monomorphically to the unit. -/
theorem moved_nonzero [IsIntegral Y] {D Z : Scheme.{0}} (v : D ⟶ T) [IsClosedImmersion v]
    (u : Z ⟶ Y) [IsClosedImmersion u] (w : Z ⟶ D)
    (hw : u ≫ b = w ≫ v) (hk : u.ker = v.ker.comap b)
    (hv : CartierEquations v) (hu : CartierEquations u) (d : lineDual L ≅ ideal v) :
    (d.hom ≫ inclusion v) ≫ ρ ≠ 0 := by
  let a := Scheme.Modules.pullbackPushforwardAdjunction b
  let t := WP.Geometry.SectionConormal.Comparison.beta v u b w hw
  let _ : IsIso t := cartierBeta_isIso_of_regular_local_equations v u b w hw hk hv hu
  let s := (P).map d.hom ≫ t ≫ inclusion u
  have hs : s ≠ 0 := by
    obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top (b y))
    let _ : Nonempty (b ⁻¹ᵁ O i) := ⟨⟨y, hi⟩⟩
    exact mono_not_zero _ s _ (pulledFrame T _ (lineDualFrame L O F i) b)
  have h : a.homEquiv _ _ s = (d.hom ≫ inclusion v) ≫ ρ := by
    unfold s
    rw [a.homEquiv_naturality_left, a.homEquiv_naturality_right]
    have ht : a.homEquiv _ _ t = WP.Geometry.SectionConormal.Comparison.theta v u b w hw :=
      (a.homEquiv _ _).apply_symm_apply _
    rw [ht, theta_inclusion, Category.assoc]
    rfl
  intro hz
  apply hs
  apply (a.homEquiv _ _).injective
  rw [h, hz]
  change 0 = a.unit.app _ ≫ (G).map 0
  rw [Functor.map_zero, comp_zero]

end WP.NefFoundations.NativeCuts

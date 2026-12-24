import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneLocalAdjoint

/-! A local test for morphisms out of an actual inverse-image module. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne

open Opposite WP.Geometry.ModuleHomSheaf.Pullback
open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open TopologicalSpace

namespace Sections

variable {X Y : Scheme.{0}} {M : X.Modules} {N : Y.Modules}
    (f : Y ⟶ X) (a b : (Scheme.Modules.pullback f).obj M ⟶ N)

theorem send_restrict {U W : X.Opens} {V : Y.Opens} (h : W ≤ U) (k : V ≤ f ⁻¹ᵁ W)
    (x : Γ(M,U)) :
    send f a k (openModuleRestriction M h x) =
      send f a (k.trans (f.preimage_mono h)) x := by
  let t := ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _) a
  change N.val.map (homOfLE k).op (t.val.app (op W) (M.val.map (homOfLE h).op x)) = _
  rw [PresheafOfModules.naturality_apply t.val (homOfLE h).op x]
  exact (openModuleRestriction_trans N (f.preimage_mono h) k (t.app U x)).symm

theorem send_ext
    (h : ∀ U : X.Opens, ∀ y : ↥(f ⁻¹ᵁ U),
      ∃ W : X.Opens, W ≤ U ∧ ∃ (V : Y.Opens) (k : V ≤ f ⁻¹ᵁ W),
        y.val ∈ V ∧ ∀ x : Γ(M,W), send f a k x = send f b k x) : a = b := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).injective
  apply schemeHom_ext_apply
  intro U x
  choose W hw V k hy hx using h U
  let H : TopCat.Sheaf AddCommGrpCat Y := (SheafOfModules.toSheaf Y.ringCatSheaf).obj N
  have hv : f ⁻¹ᵁ U ≤ iSup V := by
    intro y hm
    exact Opens.mem_iSup.mpr ⟨⟨y,hm⟩,hy _⟩
  apply H.eq_of_locally_eq' V _ (fun y => homOfLE ((k y).trans (f.preimage_mono (hw y)))) hv
  intro y
  have he := hx y (openModuleRestriction M (hw y) x)
  rw [send_restrict, send_restrict] at he
  exact he

end Sections

end WP.AlgebraicGeometry.MarkedCurves.Deligne

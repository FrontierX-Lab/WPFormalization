import Papers.WP.Proof.Geometry.LocallyFreeModuleHomPullbackIso

/-! A projection formula for internal Hom with a locally framed source. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

variable {Y X : Scheme.{0}} (a : Y ⟶ X) (L : X.Modules) (N : Y.Modules)

local notation "F" => Scheme.Modules.pullback a
local notation "G" => Scheme.Modules.pushforward a
local notation "A" => Scheme.Modules.pullbackPushforwardAdjunction a

/-- The true comparison is obtained by pulling back local maps and
postcomposing with the adjunction counit. -/
def homDirectImageMap :
    homSheaf X L ((G).obj N) ⟶ (G).obj (homSheaf Y ((F).obj L) N) :=
  coefficientMap a L ((G).obj N) ≫ (G).map
    (mapHom Y ((F).obj L) ((F).obj ((G).obj N)) (𝟙 _) ((A).counit.app N))

private theorem framePost {U V : Y.Opens} {D B : Y.Modules}
    (e : D.over U ≅ (SheafOfModules.unit Y.ringCatSheaf).over U) (h : V ≤ U)
    (t : HomSection Y D B V) (g : B ⟶ N) :
    frameCoefficientEquiv Y D N e h ((mapHom Y D B (𝟙 D) g).app V t) =
      Scheme.Modules.Hom.app g V (frameCoefficientEquiv Y D B e h t) := by
  rfl

set_option maxHeartbeats 1600000 in
-- In a local frame the unit-counit composite on coefficients is the identity.
/-- The projection comparison is literally the identity in the two given frames. -/
theorem homDirectImageMap_frame {U V : X.Opens}
    (e : L.over U ≅ (SheafOfModules.unit X.ringCatSheaf).over U) (h : V ≤ U)
    (t : HomSection X L ((G).obj N) V) :
    frameCoefficientEquiv Y ((F).obj L) N (pulledFrame X L e a) (a.preimage_mono h)
      ((homDirectImageMap a L N).app V t) = frameCoefficientEquiv X L ((G).obj N) e h t := by
  let s := (coefficientMap a L ((G).obj N)).app V t
  refine (framePost N (pulledFrame X L e a) (a.preimage_mono h) s ((A).counit.app N)).trans ?_
  dsimp only [s]
  rw [frameCoefficient_originalMap X L ((G).obj N) e a h t]
  let x := frameCoefficientEquiv X L ((G).obj N) e h t
  refine (schemeHom_comp_apply ((A).unit.app ((G).obj N))
    ((G).map ((A).counit.app N)) V x).symm.trans ?_
  rw [Adjunction.right_triangle_components]
  rfl

set_option maxRecDepth 3000 in
set_option maxHeartbeats 2100000 in
-- The local comparison is bijective on every member of a basis.
/-- The original internal Hom with a line commutes with every direct image.
No flatness, separation, or finiteness hypothesis is required. -/
def homDirectImageIso {ι : Type} (O : ι → X.Opens) (hO : iSup O = ⊤)
    (e : ∀ i, L.over (O i) ≅ (SheafOfModules.unit X.ringCatSheaf).over (O i)) :
    homSheaf X L ((G).obj N) ≅ (G).obj (homSheaf Y ((F).obj L) N) := by
  let I := {p : ι × X.Opens // p.2 ≤ O p.1}
  let U (k : I) := k.val.2
  have hBasis : Opens.IsBasis (Set.range U) := by
    rw [Opens.isBasis_iff_nbhd]
    intro W x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top x)
    exact ⟨W ⊓ O i, ⟨⟨(i, W ⊓ O i), inf_le_right⟩, rfl⟩, ⟨hx, hi⟩, inf_le_left⟩
  let c := homDirectImageMap a L N
  have hc : IsIso ((SheafOfModules.toSheaf X.ringCatSheaf).map c) := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis hBasis
    intro k
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    let D := frameCoefficientEquiv X L ((G).obj N) (e k.val.1) k.property
    let E := frameCoefficientEquiv Y ((F).obj L) N (pulledFrame X L (e k.val.1) a)
      (a.preimage_mono k.property)
    have h (s : HomSection X L ((G).obj N) (U k)) : E (c.app (U k) s) = D s :=
      homDirectImageMap_frame a L N (e k.val.1) k.property s
    change Function.Bijective (fun s : HomSection X L ((G).obj N) (U k) => c.app (U k) s)
    constructor
    · intro s t hst
      apply D.injective
      exact (h s).symm.trans ((congrArg E hst).trans (h t))
    · intro z
      refine ⟨D.symm (E z), E.injective ?_⟩
      exact (h _).trans (D.apply_symm_apply _)
  have hp : IsIso ((Scheme.Modules.toPresheaf X).map c) := by
    change IsIso ((sheafToPresheaf _ AddCommGrpCat).map
      ((SheafOfModules.toSheaf X.ringCatSheaf).map c))
    infer_instance
  let : IsIso c := isIso_of_reflects_iso c (Scheme.Modules.toPresheaf X)
  exact asIso c

end WP.NefFoundations.NativeCuts

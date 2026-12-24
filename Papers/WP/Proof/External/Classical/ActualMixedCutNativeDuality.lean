import Papers.WP.Proof.External.Classical.ActualClosedCartierCurveCut
import Papers.WP.Proof.External.Classical.ActualClosedCurveNativeDuality
import Papers.WP.Proof.AlgebraicGeometry.ActualRankOneFramePowers

/-!
# Duality on actual mixed restrictions

The direct-image formula identifies the two ambient twists with a
single locally free sheaf of rank one on the prestable curve. Its
quasi-coherence and local frames follow from the ambient frames.
-/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open WP.AlgebraicGeometry WP.AlgebraicGeometry.MarkedCurves
open WP.Geometry.ModuleHomSheaf WP.Geometry.ModuleHomSheaf.LineFrame
open WP.Geometry.ModuleHomSheaf.Pullback

namespace WP.NefFoundations.NativeCuts

open CategoryTheory.Limits WP.Geometry.Prestable WP.Geometry.SectionConormal
open WP.AlgebraicGeometry.AffineH1 WP.AlgebraicGeometry.ProjectiveH1
open WP.AlgebraicGeometry.CurveGenus

variable {X Y : Scheme.{0}}

private theorem framed_quasicoherent (N : Y.Modules) {ι : Type} (O : ι → Y.Opens)
    (hO : iSup O = ⊤)
    (F : ∀ i, N.over (O i) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (O i))) :
    N.IsQuasicoherent := by
  let U (i j : ι) : Γ(Y, O i ⊓ O j) := actualOpenFrameTransition O F i j
  let D := actualZariskiGluedLine O U
  let e : N ≅ D := actualRankOneCoordinatesIso O F hO
  have h : (actualZariskiGluedLine O (fun i j => U i j ^ 1)).IsLocallyFree :=
    actualZariskiLinePower_locallyFree O F hO 1
  let _ : D.IsLocallyFree := by simpa only [pow_one] using h
  exact (SheafOfModules.isQuasicoherent _).prop_of_iso e.symm (inferInstance : D.IsQuasicoherent)

variable (b : Y ⟶ X) (L D : X.Modules) {ι κ : Type} (O : ι → X.Opens) (P : κ → X.Opens)
    (hO : iSup O = ⊤) (hP : iSup P = ⊤)
    (F : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (G : ∀ j, D.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j)))

local notation "R" => Scheme.Modules.pullback b
local notation "S" => Scheme.Modules.pushforward b
local notation "M" => homSheaf Y (Functor.obj R L) (homSheaf Y (Functor.obj R D) (unit Y))

/-- Two successive twists on the direct image are the direct image of the
successively twisted structure module on the curve itself. -/
def doubleHomCutIso (h₁ : iSup O = ⊤) (h₂ : iSup P = ⊤)
    (f : ∀ i, L.over (O i) ≅ SheafOfModules.unit (X.ringCatSheaf.over (O i)))
    (g : ∀ j, D.over (P j) ≅ SheafOfModules.unit (X.ringCatSheaf.over (P j))) :
    homSheaf X L (homSheaf X D (cutModule b)) ≅ (S).obj M :=
  homIso X (Iso.refl L) (homDirectImageIso b D (unit Y) P h₂ g) ≪≫
    homDirectImageIso b L _ O h₁ f

include hO hP F G in
/-- The actual simultaneous preimage cover trivializes both pulled lines. -/
theorem doubleHomCut_frames :
    ∃ (W : ι × κ → Y.Opens), iSup W = ⊤ ∧
      Nonempty (∀ k, (M).over (W k) ≅ SheafOfModules.unit (Y.ringCatSheaf.over (W k))) := by
  let W (k : ι × κ) := (b ⁻¹ᵁ O k.1) ⊓ (b ⁻¹ᵁ P k.2)
  refine ⟨W, ?_, ⟨?_⟩⟩
  · apply top_unique
    intro y _
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hO.symm ▸ Opens.mem_top (b y))
    obtain ⟨j, hj⟩ := Opens.mem_iSup.mp (hP.symm ▸ Opens.mem_top (b y))
    exact Opens.mem_iSup.mpr ⟨(i, j), hi, hj⟩
  · intro k
    let f := restrictedFrame Y ((R).obj L) (pulledFrame X L (F k.1) b)
      (show W k ≤ b ⁻¹ᵁ O k.1 from inf_le_left)
    let g := restrictedFrame Y ((R).obj D) (pulledFrame X D (G k.2) b)
      (show W k ≤ b ⁻¹ᵁ P k.2 from inf_le_right)
    exact overHomFrameIso Y _ _ f ≪≫ overHomFrameIso Y _ _ g

variable {K : Type} [Field K] (q : X ⟶ Spec (CommRingCat.of K))

include hO hP F G in
/-- The actual one-sided canonical duality criterion for the twice twisted
curve direct image. There are no comparison or local-freeness inputs. -/
theorem doubleHomCut_nativeH1 [IsClosedImmersion b] [IsAlgClosed K] [CharZero K]
    [CompactSpace X] [Y.IsSeparated] [IsReduced Y] {g : ℕ}
    (p : PrestableFieldFibre (b ≫ q) g)
    (C : ∀ y : Y, ActualRelativeCanonicalModuleFrame (b ≫ q) y)
    (hz : Subsingleton (homSheaf X L (homSheaf X D (cutModule b)) ⟶
      (S).obj (actualCanonicalModuleAtlasLine C))) :
    Subsingleton (actualNativeAffineModuleCohomology q
      (homSheaf X L (homSheaf X D (cutModule b))) 1) := by
  let _ := structureHasExt X
  obtain ⟨W, hw, ⟨e⟩⟩ := doubleHomCut_frames b L D O P hO hP F G
  let _ := framed_quasicoherent M W hw e
  let c := doubleHomCutIso b L D O P hO hP F G
  have hh := closed_pushforward_nativeH1_zero q b p C M W e hw
    ⟨fun x y => (cancel_epi c.hom).mp (hz.elim _ _)⟩
  let j := (SheafOfModules.toSheaf X.ringCatSheaf).mapIso c
  have hj : Function.LeftInverse (Sheaf.H.map j.inv 1) (Sheaf.H.map j.hom 1) := by
    intro x
    rw [← Sheaf.H.map_comp_apply, j.hom_inv_id, Sheaf.H.map_id_apply]
  exact ⟨fun x y => hj.injective (hh.elim _ _)⟩

end WP.NefFoundations.NativeCuts

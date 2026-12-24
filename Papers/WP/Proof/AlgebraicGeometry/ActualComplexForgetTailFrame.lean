import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailReconstruct
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailSplitConormal

/-! Both marked cotangents restrict to actual frames of the three-pointed tail. -/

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

namespace Tail

open Scheme.IdealSheafData

local notation:max "pt " K:max => Spec (CommRingCat.of K)

variable {A B C D S T U V W X : Scheme.{0}}

open WP.Geometry.SectionConormal WP.Geometry.SectionConormal.Comparison
open WP.Geometry.SectionConormal.BaseChange WP.Geometry.IntrinsicConormalMatching.Coherence
open SepTree.Cutting

def OnTail (t : Fin n) (p : Fin (n + 1)) (q : Fin 3) : Prop :=
  (p = 0 ∧ q = 0) ∨ (p = t.succ ∧ q = 1)

variable {F : StableMarkedCurveFamily S g n} {D : StableMarkedCurveFamily S 0 3}
    {G : StableMarkedCurveFamily S g (n + 1)} {t : Fin n} {p : Fin (n + 1)} {q : Fin 3}
    (H : Split F t D G) (h : OnTail t p q)

theorem Split.mark (h : OnTail t p q) : D.prestable.marks q ≫ H.j = G.prestable.marks p := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact H.fresh.symm
  exact H.here.symm

def Split.map (h : OnTail t p q) : markedCotangent G p ⟶ markedCotangent D q :=
  (Scheme.Modules.pullbackId S).inv.app (conormal (G.prestable.marks p)) ≫
    conormalMap (G.prestable.marks p)
    (D.prestable.marks q) H.j (𝟙 _) ((H.mark h).trans (Category.id_comp _).symm)

theorem Split.map_iso [IsReduced G.prestable.curve] (h : OnTail t p q) :
    IsIso (H.map h) := by
  have hi : IsIso (conormalMap (G.prestable.marks p) (D.prestable.marks q) H.j (𝟙 _)
      ((H.mark h).trans (Category.id_comp _).symm)) := by
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact H.fresh_iso
    exact H.here_iso
  unfold Split.map
  infer_instance

variable {G' : StableMarkedCurveFamily A g (n + 1)} {w : S ⟶ A}
    (J : Split F t D (cartesianStableFamily G' w))

def Split.frame [IsReduced (cartesianStableFamily G' w).prestable.curve]
    (h : OnTail t p q) (r : unit A ≅ markedCotangent G' p) :
    unit S ≅ markedCotangent D q :=
  inducedFrame G' w p r ≪≫ @asIso _ _ _ _ (J.map h) (J.map_iso h)

theorem Split.frame_eq [IsReduced (cartesianStableFamily G' w).prestable.curve]
    (h : OnTail t p q) (r : unit A ≅ markedCotangent G' p) :
    (J.frame h r).hom = (framePullback w r).hom ≫ conormalMap (G'.prestable.marks p)
      (D.prestable.marks q) (J.j ≫ pullback.fst G'.prestable.projection w) w
      (by
        rw [← Category.assoc, J.mark h]
        exact cartesianMarks_fst _ _ _ G'.prestable.section_eq p) := by
  simp only [Split.frame,inducedFrame,Split.map,asIso_hom,Iso.trans_hom,
    Category.assoc (obj := S.Modules)]
  unfold stableMarkedCotangent_baseChangeMap markedCotangent
  rw [conormal_post]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

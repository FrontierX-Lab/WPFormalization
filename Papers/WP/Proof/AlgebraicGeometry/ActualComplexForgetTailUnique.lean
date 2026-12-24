import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailRigid
import Papers.WP.Proof.AlgebraicGeometry.ActualClutchAttachmentSectionUnique

/-! Rigidity of a retraction comparison and descent of a three-point tail. -/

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

open SepTree.Cutting WP.Geometry.ProjectiveNodeComponents WP.Geometry.NonzeroProjectiveLine
open Clutch.Contract

abbrev three : StableMarkedCurveFamily k 0 3 := complexTrinionStableFamily (𝟙 k)

variable {K : Type} [Field K] [IsAlgClosed K] [CharZero K]
    {F : StableMarkedCurveFamily (pt K) g n} {t : Fin n}
    {G : StableMarkedCurveFamily (pt K) g (n + 1)}

theorem Split.unique (A : StableMarkedCurveFamily S g (n + 1)) (x : pt K ⟶ S)
    (y : pt K ⟶ k) [IsReduced G.prestable.curve]
    (I : Split F t (cartesianStableFamily three y) G)
    (J : Split F t (cartesianStableFamily three y) (cartesianStableFamily A x))
    (c : (cartesianStableFamily A x).prestable.curve ⟶ F.prestable.curve)
    (hc : J.i ≫ c = 𝟙 _) (hu : ∀ i, i ≫ c = 𝟙 _ → i = J.i) :
    ∃! a : G ⟶ cartesianStableFamily A x, I.i ≫ a.iso.hom ≫ c = 𝟙 _ := by
  let _ : IsReduced (cartesianStableFamily A x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced A.prestable x
  obtain ⟨a,ha,hj⟩ := I.iso J
  refine ⟨a,by dsimp only; rw [← Category.assoc,ha,hc],?_⟩
  intro b hb
  apply MarkedFamilyIso.ext_iso
  apply Iso.ext
  apply (pushout_of_cover I.meet I.cover).hom_ext
  · rw [ha]
    exact hu _ ((Category.assoc _ _ _).trans hb)
  let e := complexTrinionGeometricFibreMarkedIso (𝟙 k) K y
  have h : (I.transfer (𝟙 _) (𝟙 _) b).j = J.j :=
    Split.rigid A x y _ J e.iso.symm ((e.iso.inv_comp_eq).mpr e.hom_over.symm)
  change 𝟙 _ ≫ I.j ≫ b.iso.hom = J.j at h
  rw [Category.id_comp] at h
  exact h.trans hj.symm

variable {A : Family g (n + 1)} [IsAffine A.base] [IsReduced A.base]
    (hr : 2 < 2 * g + n) (t : Fin n)

abbrev drop (hr : 2 < 2 * g + n) (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base] :=
  (stableSystem hr).obj A

def collision (hr : 2 < 2 * g + n) (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (t : Fin n) : Prop :=
  A.family.prestable.marks 0 ≫ (drop hr A).c = (drop hr A).old.prestable.marks t

theorem collision_of_map {B : Family g (n + 1)} [IsAffine B.base] [IsReduced B.base]
    (a : B ⟶ A)
    (h : a.baseMap ≫ A.family.prestable.marks 0 ≫ (drop hr A).c =
      a.baseMap ≫ (drop hr A).old.prestable.marks t) :
    collision hr B t := by
  obtain ⟨w,hw,he⟩ := (stableSystem hr).map a
  apply hw.hom_ext
  · rw [Category.assoc,he,← Category.assoc,a.marks,Category.assoc,
      compatible_marks a _ _ he t]
    exact h
  rw [Category.assoc,(drop hr B).over_base,B.family.prestable.section_eq,
    (drop hr B).old.prestable.section_eq]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

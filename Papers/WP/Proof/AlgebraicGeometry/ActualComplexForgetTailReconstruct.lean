import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailUnique

/-! Reconstructing the actual family from its insertion at every geometric point. -/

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


open SepTree.Cutting

variable (A : Family g (n + 1)) [IsAffine A.base] [IsReduced A.base]
    (hr : 2 < 2 * g + n) (t : Fin n)

def hasSplits : Prop :=
  let D := drop hr A
  ∀ (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ A.base),
    ∃ J : Split (cartesianStableFamily D.old x) t (cartesianStableFamily three (x ≫ A.ground))
      (cartesianStableFamily A.family x), J.i ≫ fibreMap x D.c D.over_base = 𝟙 _

set_option maxHeartbeats 1800000 in
-- Both occurrences of the fixed trinion differ by the canonical iterated-pullback comparison.
theorem point_test (h : collision hr A t) (e : hasSplits A hr t)
    (I : Insert (drop hr A).old t (cartesianStableFamily three A.ground))
    (K : Type) [Field K] [IsAlgClosed K] (x : pt K ⟶ A.base) :
    ∃! u : cartesianStableFamily I.family x ⟶ cartesianStableFamily A.family x,
      test I.i (drop hr A).c I.hi (drop hr A).over_base x u := by
  let _ : CharZero K := actualPointedPrestableGeometricFibre_charZero x
    (A.ground ≫ Spec.algebraMap ℚ ℂ)
  let _ : IsReduced (cartesianStableFamily I.family x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced I.family.prestable x
  obtain ⟨J,hJ⟩ := e K x
  let v := (cartesianStableFamilyComposition A.ground x).inv.app three
  let J' := (I.split.pull x).transfer (𝟙 _) v (𝟙 _)
  have he : J'.i = fibreMap x I.i I.hi := by
    change 𝟙 _ ≫ fibreMap x I.i I.hi ≫ 𝟙 _ = _
    rw [Category.id_comp,Category.comp_id]
  have hu := collision_section_unique A hr t x (congrArg (x ≫ ·) h) J.i
  have ht := Split.unique A.family x (x ≫ A.ground) J' J _ hJ
    (fun i hi => hu i hJ hi)
  rw [he] at ht
  exact ht

theorem reconstruct (h : collision hr A t) (e : hasSplits A hr t) :
    Nonempty (Split (drop hr A).old t (cartesianStableFamily three A.ground) A.family) := by
  let D := drop hr A
  let F := D.old
  let _ := F.prestable.proper
  let _ := F.prestable.flat
  let _ := F.prestable.lfp
  let _ := F.prestable.reduced
  obtain ⟨I⟩ := insert F t (cartesianStableFamily three A.ground)
  obtain ⟨u⟩ := compare I.i D.c I.hi D.over_base A.ground (by omega)
    (point_test A hr t h e I)
  exact ⟨I.split.transfer (𝟙 _) (𝟙 _) u⟩

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

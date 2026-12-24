import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailValue
import Papers.WP.Proof.AlgebraicGeometry.ActualComplexForgetTailLocus

/-! Regular extension of the rigid tail-frame coordinate on a reduced affine base. -/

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

variable {t : Fin n} {p : Fin (n + 1)} {q : Fin 3} (h : OnTail t p q)
    (b : unit k ≅ markedCotangent three q)

def Value (G : StableMarkedCurveFamily S g (n + 1)) (r : unit S ≅ markedCotangent G p)
    (x : Point S) (a : ℂ) : Prop :=
  let _ : IsReduced (cartesianStableFamily G x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced G.prestable x
  ∃ (F : StableMarkedCurveFamily k g n) (H : Split F t model (cartesianStableFamily G x)),
    a = complexPointEval (𝟙 k) (H.unitAt h r (inducedFrame three (𝟙 k) q b)).val

theorem extend (G : Family g (n + 1)) [IsReduced G.base] [IsAffine G.base]
    (hr : 2 < 2 * g + n) (r : unit G.base ≅ markedCotangent G.family p) :
    ∃ a : Γ(G.base, ⊤), ∀ x : Point G.base, x ≫ G.ground = 𝟙 _ → meet G hr t x →
      Value h b G.family r x (complexPointEval x a) := by
  obtain ⟨T,j,F,hj,hf,⟨H⟩,e⟩ := locus G hr t
  let u := H.unitAt h r (inducedFrame three (j ≫ G.ground) q b)
  obtain ⟨a,ha⟩ := j.app_surjective ⊤ (isAffineOpen_top G.base) u.val
  refine ⟨a,?_⟩
  intro x hx hm
  obtain ⟨z,hz⟩ := e x hm
  have hv : z ≫ j ≫ G.ground = 𝟙 _ := by rw [← Category.assoc,hz,hx]
  let _ : IsReduced (cartesianStableFamily G.family x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced G.family.prestable x
  refine ⟨_,H.evaluate hz hv,?_⟩
  rw [← H.evaluate_value hz hv]
  have he : j.appTop a = u.val := ha
  change complexPointEval x a = complexPointEval z u.val
  rw [← he,complexPointEval_comap,hz]

variable {h b} {G : StableMarkedCurveFamily S g (n + 1)}
    {G' : StableMarkedCurveFamily T g (n + 1)}
    {r : unit S ≅ markedCotangent G p} {r' : unit T ≅ markedCotangent G' p}
    {x : Point S} {y : Point T} {a a' : ℂ}

theorem Value.nonzero (u : Value h b G r x a) : a ≠ 0 := by
  let _ : IsReduced (cartesianStableFamily G x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced G.prestable x
  obtain ⟨_,H,rfl⟩ := u
  exact ((H.unitAt h r (inducedFrame three (𝟙 k) q b)).isUnit.map
    (complexPointEval (𝟙 k))).ne_zero

set_option maxHeartbeats 1400000 in
-- The original isomorphism must carry both inclusions of the normalized trinion to each other.
theorem Value.natural (u : Value h b G r x a) (v : Value h b G' r' y a')
    (m : cartesianStableFamily G x ⟶ cartesianStableFamily G' y) :
    complexPointEval (𝟙 k) (markedCotangentTransition m p r r').val * a = a' := by
  let _ : IsReduced (cartesianStableFamily G x).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced G.prestable x
  let _ : IsReduced (cartesianStableFamily G' y).prestable.curve :=
    actualPointedPrestableGeometricFibre_isReduced G'.prestable y
  obtain ⟨F,H,rfl⟩ := u
  obtain ⟨F',H',rfl⟩ := v
  let e := complexTrinionGeometricFibreMarkedIso (𝟙 k) ℂ (𝟙 k)
  have he : (H'.transfer (𝟙 _) (𝟙 _) m.symm).j = H.j :=
    Split.rigid G x (𝟙 k) _ H e.iso.symm ((e.iso.inv_comp_eq).mpr e.hom_over.symm)
  change 𝟙 _ ≫ H'.j ≫ m.iso.inv = H.j at he
  rw [Category.id_comp] at he
  rw [← map_mul,← Units.val_mul,Split.transition h H H' r r' _ m he]

end Tail


end WP.AlgebraicGeometry.MarkedCurves.ComplexEtale.Forget

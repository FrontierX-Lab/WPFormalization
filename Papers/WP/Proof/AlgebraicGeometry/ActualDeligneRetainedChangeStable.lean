import Papers.WP.Proof.AlgebraicGeometry.ActualDeligneRetainedGauge
import Papers.WP.Proof.AlgebraicGeometry.ActualDelignePulledMarkedFrameDirect

/-! Transport of retained stability and the cotangent on an iterated pullback. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

open WP.Geometry.Prestable WP.Geometry.SectionConormal WP.Geometry.ModuleHomSheaf
open WP.Geometry.ModuleHomSheaf.UnitPullback WP.Geometry.ModuleHomSheaf.Pullback
open Scheme.IdealSheafData WP.Geometry.SectionConormal.Comparison Sections

local notation:max "pt " R:max => Spec (CommRingCat.of R)

namespace Valuation
open ArbitraryLogarithmic

variable {R : Type} [CommRing R] {g n : ℕ}
    (j : Fin (n + 1))
    {F G : StableMarkedCurveFamily (pt R) g (n + 1)}
    (h : HasFiniteGeometricAutomorphisms (Relative.retained F j))
    (k : HasFiniteGeometricAutomorphisms (Relative.retained G j))


open WP.Geometry.IntrinsicConormalMatching.Coherence
local notation "γ" => Scheme.ΓSpecIso (CommRingCat.of R)
local notation "U" => kept F j h
local notation "W" => kept G j k

theorem change_stable (e : F ≅ G)
    (hf : HasFiniteGeometricAutomorphisms (Relative.retained F j)) :
    HasFiniteGeometricAutomorphisms (Relative.retained G j) := by
  intro T _ _ t
  let d := (cartesianStableFamilyFunctor t).map e.inv
  let a : MarkedFamilyIso
      (pullback.snd G.prestable.projection t) (pullback.snd F.prestable.projection t)
      (fibreMarks (Relative.retained G j) t) (fibreMarks (Relative.retained F j) t) :=
    ⟨d.iso,d.hom_over,fun i => d.marks (j.succAbove i)⟩
  let _ : Finite (MarkedFamilyIso
      (pullback.snd F.prestable.projection t) (pullback.snd F.prestable.projection t)
      (fibreMarks (Relative.retained F j) t) (fibreMarks (Relative.retained F j) t)) := hf T t
  exact Finite.of_injective a.automorphismEquiv a.automorphismEquiv.injective

theorem markValue_direct {S : Scheme.{0}} {T : Type} [CommRing T]
    (A : StableMarkedCurveFamily S g (n + 1))
    (p : pt R ⟶ S) (t : pt T ⟶ pt R) (r : unit S ≅ markedCotangent A j) :
    markValue j (direct A p t) (pulledFrame A (t ≫ p) j r)
      (pulledFrame (cartesianStableFamily A p) t j (pulledFrame A p j r)) = 1 := by
  unfold markValue
  rw [← Iso.trans_assoc,pulledFrame_direct,Iso.self_symm_id]
  exact map_one _

end Valuation

end WP.AlgebraicGeometry.MarkedCurves.Deligne.Retained

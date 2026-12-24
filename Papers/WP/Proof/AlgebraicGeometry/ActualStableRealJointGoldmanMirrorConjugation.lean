import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointGoldmanMirrorInverseLift

/-! A mirror conjugates the full oriented marking group and its inner subgroup. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter WP.Geometry.Cohomology
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint WPSource

namespace Physical.Holonomy.Goldman.Periods

open Pieces Pieces.Moving.FibreIntegral Physical.Liouville BorderedWP Origin
open scoped Matrix.Norms.Elementwise


namespace Reflection

open Filling.Developing.Mirror WP.V5.Local.ConformalWitness.ScreenedFiniteCap
open scoped UpperHalfPlane

variable {n : ℕ} {G : CofiniteSurfaceGroup} (P : PeripheralSystem G.val n)
  {M : WPSource.GeometricMarkingGroup P} (C : BorderedWP.InversePrecompositionAction P 0 M)
local notation "Raw" => BorderedWP.MarkedRepresentation P 0
local notation "Word" => Deck G.val
local notation "X₀" => BorderedWP.MarkedClass P 0

variable (e : MulAut (Deck G.val)) (L : ℍ ≃ₜ ℍ)
  (hL : ∀ (a : Deck G.val) z, L ((a : PSL2) • z) = (e a : PSL2) • L z)
  (he : ∀ i, IsConj (P.generator i)⁻¹ (e (P.generator i)))

include hL he in
theorem inverse_change (d : MulAut Word) (hd : GeometricMarkingChange P d) :
    GeometricMarkingChange P (e⁻¹ * d * e) := by
  obtain ⟨hg,T,hT,ht⟩ := hd
  constructor
  · intro i
    obtain ⟨b,hb⟩ := preserves P e d hg (fun j => Or.inr (he j)) i
    refine ⟨e.symm b,?_⟩
    change e.symm (d (e (P.generator i))) = _
    rw [hb,map_mul,map_mul,map_inv,e.symm_apply_apply]
  refine ⟨L.trans (T.trans L.symm),?_,fun a z => ?_⟩
  · obtain ⟨H,h₀,h₁,hc,hk⟩ := hT
    refine ⟨fun t => L.trans ((H t).trans L.symm),?_,?_,?_,?_⟩
    · dsimp only
      rw [h₀]
      exact Homeomorph.ext L.symm_apply_apply
    · exact congrArg (fun k : ℍ ≃ₜ ℍ => L.trans (k.trans L.symm)) h₁
    · exact L.symm.continuous.comp
        (hc.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))
    exact L.symm.continuous.comp
      (hk.comp (continuous_fst.prodMk (L.continuous.comp continuous_snd)))
  change L.symm (T (L ((a : PSL2) • z))) = _
  rw [hL,ht,inverse_lift e L hL]
  rfl

include hL he in
theorem conjugation_lift (M : GeometricMarkingGroup P) :
    ∃ E : MulAut M.geometricAut, (∀ d : M.geometricAut, (E d).val = e⁻¹ * d.val * e) ∧
      M.inner.map E.toMonoidHom = M.inner := by
  let A := M.geometricAut
  let E : MulAut A := {
    toFun d := ⟨e⁻¹ * d.val * e,(M.geometric_mem _).mpr
      (inverse_change P e L hL he d.val ((M.geometric_mem _).mp d.property))⟩
    invFun d := ⟨e * d.val * e⁻¹,(M.geometric_mem _).mpr (by
      have h := inverse_change P e.symm L.symm (inverse_lift e L hL)
        (inverse_labels P e he) d.val ((M.geometric_mem _).mp d.property)
      change GeometricMarkingChange P ((e⁻¹)⁻¹ * d.val * e⁻¹) at h
      rwa [inv_inv] at h)⟩
    left_inv d := Subtype.ext (show e * (e⁻¹ * d.val * e) * e⁻¹ = d.val by group)
    right_inv d := Subtype.ext (show e⁻¹ * (e * d.val * e⁻¹) * e = d.val by group)
    map_mul' a b := Subtype.ext (show e⁻¹ * (a.val * b.val) * e =
      e⁻¹ * a.val * e * (e⁻¹ * b.val * e) by group)
  }
  refine ⟨E,fun _ => rfl,?_⟩
  ext d
  rw [Subgroup.mem_map]
  constructor
  · rintro ⟨c,hc,rfl⟩
    obtain ⟨t,ht⟩ := (M.inner_mem c).mp hc
    apply (M.inner_mem _).mpr
    refine ⟨e.symm t,?_⟩
    change e⁻¹ * c.val * e = _
    rw [ht]
    apply MulEquiv.ext
    intro b
    change e.symm (t * e b * t⁻¹) = _
    rw [map_mul,map_mul,map_inv,e.symm_apply_apply]
    rfl
  intro hd
  obtain ⟨t,ht⟩ := (M.inner_mem d).mp hd
  refine ⟨E.symm d,(M.inner_mem _).mpr ⟨e t,?_⟩,E.apply_symm_apply _⟩
  change e * d.val * e⁻¹ = _
  rw [ht]
  apply MulEquiv.ext
  intro b
  change e (t * e.symm b * t⁻¹) = _
  rw [map_mul,map_mul,map_inv,e.apply_symm_apply]
  rfl

end Reflection

end Physical.Holonomy.Goldman.Periods
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

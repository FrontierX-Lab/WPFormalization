import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPLabelledReconstruction
import Papers.WP.Proof.Local.WeilPetersson.ActualGeometricMarkingGroup

/-! The original moduli point is determined by its full oriented labelled
deck image, via the existing geometrical marking quotient. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common

namespace WP.V5.Brownian.BC

universe u v w
variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ψ}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {g n : ℕ} {hs : WP.Stable g n}

set_option maxHeartbeats 1300000 in
-- The two dependent actual source groups carry the same complete labelled catalogue.
/-- A positive PSL conjugacy carrying every original labelled primitive
class identifies the two original moduli points. -/
theorem actual_wp_source_point_eq_of_labelled_conjugacy
    (W : ClassicalWPTypeSource B g n hs)
    (X Y : G.Moduli g n (fun _ => 0)) (a : PSL2) :
    let ΓX := B.group g n hs X
    let ΓY := B.group g n hs Y
    ΓX.val.group.map (MulAut.conj a).toMonoidHom = ΓY.val.group →
    (∀ i : Fin n, ∃ d : Deck ΓY,
      a * ((W.sourceCusps X).peripheral.generator i : PSL2) * a⁻¹ =
        (d : PSL2) * ((W.sourceCusps Y).peripheral.generator i : PSL2) * (d : PSL2)⁻¹) →
    X = Y := by
  intro ΓX ΓY hGroup hMark
  let P := W.referencePeripheral
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (W.moduli.symm X)
  obtain ⟨σ,hσ⟩ := Quot.exists_rep (W.moduli.symm Y)
  change toUnmarkedClass ρ = W.moduli.symm X at hρ
  have hX : W.moduli (toUnmarkedClass ρ) = X := by rw [hρ,W.moduli.apply_symm_apply]
  change toUnmarkedClass σ = W.moduli.symm Y at hσ
  have hY : W.moduli (toUnmarkedClass σ) = Y := by rw [hσ,W.moduli.apply_symm_apply]
  have hSameX := W.sameSource ρ
  have hSameY := W.sameSource σ
  rw [hX] at hSameX
  rw [hY] at hSameY
  obtain ⟨b,hb,hLX⟩ := hSameX
  obtain ⟨c,hc',hLY⟩ := hSameY
  let k := b*a⁻¹*c⁻¹
  have hConj (z : PSL2) : z ∈ Deck ΓX ↔ a*z*a⁻¹ ∈ Deck ΓY := by
    change z ∈ ΓX.val.group ↔ a*z*a⁻¹ ∈ ΓY.val.group
    rw [←hGroup]
    constructor
    · intro hz
      exact ⟨z,hz,rfl⟩
    · rintro ⟨x,hx,he⟩
      have hh : x = z := (MulAut.conj a).injective he
      exact hh ▸ hx
  have hRange (z : PSL2) : z ∈ σ.val.hom.range ↔ k*z*k⁻¹ ∈ ρ.val.hom.range := by
    have h1 : c⁻¹*z*c ∈ Deck ΓY ↔ z ∈ σ.val.hom.range := by
      have he := hc' (c⁻¹*z*c)
      have hE : c*(c⁻¹*z*c)*c⁻¹ = z := by group
      rwa [hE] at he
    have h₂ := hConj (a⁻¹*(c⁻¹*z*c)*a)
    have h3 : a*(a⁻¹*(c⁻¹*z*c)*a)*a⁻¹ = c⁻¹*z*c := by group
    rw [h3] at h₂
    have h4 := hb (a⁻¹*(c⁻¹*z*c)*a)
    have h5 : b*(a⁻¹*(c⁻¹*z*c)*a)*b⁻¹ = k*z*k⁻¹ := by dsimp only [k]; group
    rw [h5] at h4
    exact h1.symm.trans (h₂.symm.trans h4)
  have hClasses : LabelledImageEquivalent P ρ σ := by
    refine ⟨k,hRange,fun j => ?_⟩
    obtain ⟨d,hd⟩ := hMark j
    obtain ⟨dX,hdX⟩ := hLX j
    obtain ⟨dY,hdY⟩ := hLY j
    let m := c * (d : PSL2) * c⁻¹ * σ.val.hom dY
    have hD : c * (d : PSL2) * c⁻¹ ∈ σ.val.hom.range := (hc' d).mp d.property
    have hM : m ∈ σ.val.hom.range :=
      σ.val.hom.range.mul_mem hD ⟨dY,rfl⟩
    have hF : k*m⁻¹*k⁻¹ * ρ.val.hom dX ∈ ρ.val.hom.range :=
      ρ.val.hom.range.mul_mem ((hRange m⁻¹).mp (σ.val.hom.range.inv_mem hM)) ⟨dX,rfl⟩
    obtain ⟨e,he⟩ := hF
    refine ⟨e,?_⟩
    have hSY : σ.val.hom (P.generator j) =
        (σ.val.hom dY)⁻¹ * c * ((W.sourceCusps Y).peripheral.generator j : PSL2) * c⁻¹ *
          σ.val.hom dY := by
      rw [hdY]
      dsimp only [P]
      group
    have hYY : ((W.sourceCusps Y).peripheral.generator j : PSL2) =
      (d : PSL2)⁻¹ * (a * ((W.sourceCusps X).peripheral.generator j : PSL2) * a⁻¹) *
        (d : PSL2) := by
      rw [hd]
      group
    rw [hSY,hYY,hdX,he]
    dsimp only [m,k,P]
    group
  have hOrb := (W.orbitDictionary ρ σ).mpr hClasses
  exact hX.symm.trans ((congrArg W.moduli (Quot.sound hOrb)).trans hY)

end WP.V5.Brownian.BC

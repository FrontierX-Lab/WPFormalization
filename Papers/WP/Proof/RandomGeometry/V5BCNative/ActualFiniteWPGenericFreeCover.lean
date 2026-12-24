import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginWPLabelledReconstruction
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPChartStabilizer
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPFreeSubchart

/-! The exact decoded labelled geometry removes the WP stabilizer at
every generic original point and gives its measured free neighborhoods. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource WP.V5.Local.Joint
open WP.V5.Local.FN WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.Common
open WP.V5.Brownian.BC.FiniteForestGeometry

namespace WP.V5.Brownian.BC

universe u v w
variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry.{u, v} Ψ}
  {H : WP.External.HyperbolicCurveGeometry.{u, v, w} G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hc : CompleteAmbient A} {B : SourceBundle A hc} {N : ℕ} {hs : WP.Stable 0 (N + 2)}

set_option maxHeartbeats 1400000 in
-- Both distinguished primitive classes are compared along the two actual source conjugacies.
/-- The actual finite labelled code of the original point certifies
trivial stabilizer for every marked lift in the same original WP source. -/
theorem actual_finite_wp_marked_lift_free_of_labelled_match
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (F : ClassicalFiniteGeometrySource) (hN : 2 ≤ N)
    (ρ : MarkedRepresentation W.referencePeripheral)
    (t : {t : StrictFiniteTree 0 // t.val.1.numLeaves = N}) (p : Equiv.Perm (Fin N))
    (h : ActualFiniteWPLabelledCodeGeometry W F (W.q (toMarkedClass ρ)) t p) :
    actualStabilizer W.referencePeripheral W.markingAction (toMarkedClass ρ) = ⊥ := by
  let X := W.q (toMarkedClass ρ)
  let Γ := B.group 0 (N+2) hs X
  let S := F.realize t.val
  let Λ := actualGroup S.geometry.atlas S.geometry.holonomy
  let P := W.referencePeripheral
  obtain ⟨b,hDeck,hLabel⟩ := h
  have hSource := W.sameSource ρ
  change IsSameLabelledSource P ρ Γ (W.sourceCusps X).peripheral at hSource
  obtain ⟨a,hA,hL⟩ := hSource
  let c := b*a⁻¹
  have hBack : ρ.val.hom.range.map (MulAut.conj a⁻¹).toMonoidHom = Γ.val.group := by
    ext g
    constructor
    · rintro ⟨z,hz,rfl⟩
      apply (hA _).mpr
      change a * (MulAut.conj a⁻¹) z * a⁻¹ ∈ ρ.val.hom.range
      rw [MulAut.conj_apply,inv_inv]
      have e : a*(a⁻¹*z*a)*a⁻¹ = z := by group
      rwa [e]
    · intro hg
      refine ⟨a*g*a⁻¹,(hA g).mp hg,?_⟩
      change (MulAut.conj a⁻¹) (a*g*a⁻¹) = g
      rw [MulAut.conj_apply,inv_inv]
      group
  have hModel : ρ.val.hom.range.map (MulAut.conj c).toMonoidHom = Λ.val.group := by
    change Γ.val.group.map (MulAut.conj b).toMonoidHom = Λ.val.group at hDeck
    rw [←WP.V5.IntrinsicLift.map_conj_comp,hBack]
    exact hDeck
  have hMarked (j : Fin (N+2)) :
      let k := Fin.cast (congrArg (fun n => n+2) t.property.symm) (labelMap N p j)
      ∃ d : Deck Λ, c * ρ.val.hom (P.generator j) * c⁻¹ =
        (d : PSL2) * (S.cusps.peripheral.generator k : PSL2) * (d : PSL2)⁻¹ := by
    intro k
    obtain ⟨d,hd⟩ := hLabel j
    obtain ⟨e,he⟩ := hL j
    let z := ρ.val.hom e
    have hz : z ∈ ρ.val.hom.range := ⟨e,rfl⟩
    have hd' : c*z*c⁻¹ ∈ Λ.val.group := hModel ▸ ⟨z,hz,rfl⟩
    let f : Deck Λ := ⟨c*z*c⁻¹,hd'⟩
    refine ⟨f⁻¹*d,?_⟩
    change _ = ((c*z*c⁻¹)⁻¹*(d : PSL2)) * (S.cusps.peripheral.generator k : PSL2) *
      ((c*z*c⁻¹)⁻¹*(d : PSL2))⁻¹
    have hD : b * ((W.sourceCusps X).peripheral.generator j : PSL2) * b⁻¹ =
      (d : PSL2) * (S.cusps.peripheral.generator k : PSL2) * (d : PSL2)⁻¹ := hd
    have hh : c * ρ.val.hom (P.generator j) * c⁻¹ =
        (c*z*c⁻¹)⁻¹ * (b * ((W.sourceCusps X).peripheral.generator j : PSL2) * b⁻¹) *
          (c*z*c⁻¹) := by
      rw [he]
      dsimp only [z,c,P]
      group
    rw [hh,hD]
    group
  let o : Fin (N+2) := Fin.last (N+1)
  have hO : Fin.cast (congrArg (fun n => n+2) t.property.symm) (labelMap N p o) =
      (⟨t.val.val.1.numLeaves+1,by omega⟩ : Fin (t.val.val.1.numLeaves+2)) := by
    apply Fin.ext
    simp [labelMap,o]
    omega
  have hR : Fin.cast (congrArg (fun n => n+2) t.property.symm) (labelMap N p 0) =
      (0 : Fin (t.val.val.1.numLeaves+2)) := by
    apply Fin.ext
    simp [labelMap]
  have ho := hMarked o
  have hr := hMarked 0
  simp only at ho hr
  rw [hO] at ho
  rw [hR] at hr
  exact actual_finite_wp_chart_stabilizer_eq_bot ρ W.markingGroup W.markingAction
    t.val S (t.property.symm ▸ hN) c o 0 hModel ho hr

/-- Almost every original WP point lies on a measured free chart at
every one of its actual marked lifts. -/
theorem actual_wp_ae_measured_free_neighborhood_of_original_BC_code
    (W : ClassicalWPTypeSource B 0 (N + 2) hs) (hN : 2 ≤ N) :
    ∀ᵐ X ∂G.wpMeasure 0 (N+2) (fun _ => 0),
      ∀ ρ : MarkedRepresentation W.referencePeripheral, W.q (toMarkedClass ρ) = X →
        ∃ V : Set (MarkedClass W.referencePeripheral),
          IsOpen V ∧ toMarkedClass ρ ∈ V ∧ MeasurableSet (W.q '' V) ∧ InjOn W.q V ∧
          (G.wpMeasure 0 (N+2) (fun _ => 0)).restrict (W.q '' V) =
            ((markedFNMeasure W.fn).restrict V).map W.q := by
  filter_upwards [actual_wp_ae_has_original_labelled_finite_BC_code W (by omega)] with X hX
  intro ρ hρ
  obtain ⟨t,p,hGeom⟩ := hX
  rw [←hρ] at hGeom
  exact actual_wp_exists_measured_free_neighborhood W (toMarkedClass ρ)
    (actual_finite_wp_marked_lift_free_of_labelled_match W actualClassicalFiniteGeometrySource
      hN ρ t p hGeom)

end WP.V5.Brownian.BC

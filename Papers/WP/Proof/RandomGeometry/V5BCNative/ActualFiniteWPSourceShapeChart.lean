import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualFiniteWPSourceFamily

/-! Forward parametrization of the original unmarked WP source, with
its exact oriented deck and all positive cusp classes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups UpperHalfPlane
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Local.WPSource WP.V5.Local.CoreMarking
open WP.V5.Brownian.BC.Geometry WP.V5.Brownian.BC.OpeningHead

namespace WP.V5.Brownian.BC.FiniteForestGeometry

open Common VertexRoot

variable {Ψ : WP.PsiTheory} {G : WP.External.WeilPeterssonGeometry Ψ}
  {H : WP.External.HyperbolicCurveGeometry G}
  {A : WP.External.HyperbolicPacking.AmbientRealization H}
  {hcomplete : CompleteAmbient A} {B : SourceBundle A hcomplete}

/-- The shape parametrizes genuine moduli points measurably, and for
all inputs the original source group and every named positive peripheral
are conjugate to the physical finite BC realization. -/
theorem exists_actual_finite_wp_source_shape_chart {s : Shape}
    (hc : ClassicalOrientedFiniteEndsMarking) (x : Coordinates s) (hx : StrictAdmissible 0 s x)
    (inst : ∀ y : Coordinates s, Fintype (Vertex (.inl ⟨s, y⟩)))
    (R : @ActualFiniteNormalizedRealization ⟨⟨s, x⟩, hx⟩ (inst x))
    (S : ∀ y : {y : Coordinates s // StrictAdmissible 0 s y},
      @ActualFiniteNormalizedRealization ⟨⟨s, y.val⟩, y.property⟩ (inst y.val))
    {hs : WP.Stable 0 (s.numLeaves + 2)} (W : ClassicalWPTypeSource B 0 (s.numLeaves + 2) hs) :
    ∃ f : {y : Coordinates s // StrictAdmissible 0 s y} →
        G.Moduli 0 (s.numLeaves + 2) (fun _ => 0),
      Measurable f ∧ ∀ y,
        let Γ := B.group 0 (s.numLeaves + 2) hs (f y)
        let Λ := (openingOldReference (S y).val).val
        ∃ a : PSL2, Γ.val.group.map (MulAut.conj a).toMonoidHom = Λ.val.group ∧
          ∀ j : Fin (s.numLeaves + 2), ∃ b : Deck Λ,
            a * ((W.sourceCusps (f y)).peripheral.generator j : PSL2) * a⁻¹ =
              (b : PSL2) * ((S y).val.cusps.peripheral.generator j : PSL2) * (b : PSL2)⁻¹ := by
  obtain ⟨ρ,hρ,hGeom⟩ := exists_actual_finite_wp_marked_shape_family hc x hx inst R S W
  let f := fun y => W.q (toMarkedClass (ρ y))
  have hMarked : Continuous (fun y => toMarkedClass (ρ y)) := continuous_quot_mk.comp hρ
  refine ⟨f,W.q_measurable.comp hMarked.measurable,fun y => ?_⟩
  dsimp only
  obtain ⟨hRange,hCusp⟩ := hGeom y
  obtain ⟨a,ha,hLabel⟩ := W.sameSource (ρ y)
  refine ⟨a,?_,fun j => ?_⟩
  · ext g
    constructor
    · rintro ⟨u,hu,rfl⟩
      change a * u * a⁻¹ ∈ Deck (openingOldReference (S y).val).val
      exact hRange ▸ (ha u).mp hu
    · intro hg
      refine ⟨a⁻¹ * g * a,(ha _).mpr ?_,?_⟩
      · have e : a * (a⁻¹ * g * a) * a⁻¹ = g := by group
        rw [e,hRange]
        exact hg
      · change a * (a⁻¹ * g * a) * a⁻¹ = g
        group
  · obtain ⟨d,hd⟩ := hLabel j
    obtain ⟨b,hb⟩ := hCusp j
    let δ : Deck (openingOldReference (S y).val).val :=
      ⟨(ρ y).val.hom d,hRange ▸ ⟨d,rfl⟩⟩
    refine ⟨δ * b,?_⟩
    change a * ((W.sourceCusps (W.moduli (toUnmarkedClass (ρ y)))).peripheral.generator j : PSL2) *
      a⁻¹ = _
    rw [hd,hb,Subgroup.coe_mul]
    change _ = ((ρ y).val.hom d * (b : PSL2)) *
      ((S y).val.cusps.peripheral.generator j : PSL2) * (((ρ y).val.hom d * (b : PSL2))⁻¹)
    group

end WP.V5.Brownian.BC.FiniteForestGeometry

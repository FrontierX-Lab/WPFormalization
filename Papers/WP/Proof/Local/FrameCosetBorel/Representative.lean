import Papers.WP.Proof.Local.FrameCosetBorel.States
import Papers.WP.Proof.Local.FrameCosetBorel.UniqueGraph
import Papers.WP.Proof.Local.FrameCosetBorel.FundamentalPoint
import Papers.WP.Proof.Local.SamplingFamily.Dirichlet
import Papers.WP.Proof.Local.TupleIntegral.PolishAndCap

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false
open Set MeasureTheory
namespace WP.V5.Local.FrameCoset
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

theorem measurableSet_frameFD_relation :
    MeasurableSet {p : SurfaceGroup × PSL2 | p.2∈frameFundamentalSet p.1} := by
  exact SamplingFamily.measurableSet_dirichletRelation.preimage
    (measurable_fst.prodMk ((continuous_id.smul continuous_const).measurable.comp measurable_snd))

/-- A genuine joint Borel representative, from the exact graph and pointwise
uniqueness. No measurability of Classical.choose is asserted by fiat. -/
theorem measurable_canonicalFrameRep :
    Measurable (fun p : SurfaceGroup × PSL2 => canonicalFrameRep p.1 p.2) := by
  let := actual_surfaceGroup_standardBorel
  apply measurable_of_borel_graph
  have hfd : MeasurableSet {p : (SurfaceGroup × PSL2) × PSL2 |
      p.2∈frameFundamentalSet p.1.1} :=
    measurableSet_frameFD_relation.preimage (measurable_fst.fst.prodMk measurable_snd)
  have hm : MeasurableSet {p : (SurfaceGroup × PSL2) × PSL2 |
      p.2*p.1.2⁻¹∈p.1.1.val.group} :=
    measurableSet_surface_membership.preimage
      (measurable_fst.fst.prodMk (measurable_snd.mul measurable_fst.snd.inv))
  convert hfd.inter hm using 1
  ext p
  exact canonicalFrameRep_iff p.1.1 p.1.2 p.2

theorem canonicalFrameRep_deck_left (Γ : SurfaceGroup) (a : Deck Γ) (g : PSL2) :
    canonicalFrameRep Γ ((a : PSL2)*g)=canonicalFrameRep Γ g := by
  symm
  apply (canonicalFrameRep_iff Γ ((a : PSL2)*g) (canonicalFrameRep Γ g)).mpr
  refine ⟨(canonicalFrameRep_property Γ g).1,?_⟩
  have he : canonicalFrameRep Γ g*((a : PSL2)*g)⁻¹=
      (canonicalFrameRep Γ g*g⁻¹)*(a : PSL2)⁻¹ := by group
  rw [he]
  exact Γ.val.group.mul_mem (canonicalFrameRep_property Γ g).2 (Γ.val.group.inv_mem a.property)

/-- This actual Borel classifier identifies exactly the original left cosets. -/
theorem canonicalFrameRep_eq_iff (Γ : SurfaceGroup) (g h : PSL2) :
    canonicalFrameRep Γ g=canonicalFrameRep Γ h ↔ g*h⁻¹∈Γ.val.group := by
  constructor
  · intro he
    have hg := (canonicalFrameRep_property Γ g).2
    have hh := (canonicalFrameRep_property Γ h).2
    rw [←he] at hh
    have hm := Γ.val.group.mul_mem (Γ.val.group.inv_mem hg) hh
    have hp : (canonicalFrameRep Γ g*g⁻¹)⁻¹*(canonicalFrameRep Γ g*h⁻¹)=g*h⁻¹ := by group
    rwa [hp] at hm
  · intro hm
    let a : Deck Γ := ⟨g*h⁻¹,hm⟩
    have he : g=(a : PSL2)*h := by dsimp [a];group
    rw [he]
    exact canonicalFrameRep_deck_left Γ a h

theorem deck_invariant_evaluates_on_rep {E : Type*} (F : SurfaceGroup × PSL2 → E)
    (hF : ∀ (Γ : SurfaceGroup) (a : Deck Γ) (g : PSL2), F (Γ,(a : PSL2)*g)=F (Γ,g))
    (Γ : SurfaceGroup) (g : PSL2) : F (Γ,canonicalFrameRep Γ g)=F (Γ,g) := by
  let a : Deck Γ := ⟨canonicalFrameRep Γ g*g⁻¹,(canonicalFrameRep_property Γ g).2⟩
  have he : canonicalFrameRep Γ g=(a : PSL2)*g := by dsimp [a];group
  rw [he]
  exact hF Γ a g

end WP.V5.Local.FrameCoset

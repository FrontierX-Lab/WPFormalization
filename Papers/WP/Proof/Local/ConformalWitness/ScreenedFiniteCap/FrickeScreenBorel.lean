import Papers.WP.Proof.Local.ActualCutFibres.ImageBorel
import Papers.WP.Proof.Local.WeilPetersson.Classical.RawFrickeRegularity
import Papers.WP.Proof.Local.ConformalWitness.ScreenedFiniteCap.WaistSideStabilizer
import Papers.WP.Proof.Local.DeckPathBorel.Tuple
import Papers.WP.Proof.Local.FullWindowGroups.ActualWindows

/-! A genuine Borel moduli screen can be tested on the actual side
subgroup with finitely many deck coordinates. The marked raw locus is
the existing one on the exact mixed zero face. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 250000

open Set MeasureTheory Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.ScreenedFiniteCap

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedSource WP.V5.Local.BorderedWP WP.V5.Local.DeckPathBorel
open WP.V5.ActualCutFibres WP.V5.Local.WindowGroup

variable {R : CofiniteSurfaceGroup} {k : ℕ}
  (S : PeripheralSystem R.val k) (Z : Set (Fin k))

local instance : MeasurableSpace (TotalRepresentation S Z) := borel (TotalRepresentation S Z)
local instance : BorelSpace (TotalRepresentation S Z) := ⟨rfl⟩

/-- Actual Borel-screen membership of an embedded holonomy group. The
representation is a point of the original mixed Fricke locus. -/
def groupInFrickeScreen (σ : Set (TotalModuli S Z)) (G : SurfaceGroup) : Prop :=
  ∃ ρ : TotalRepresentation S Z,
    (Quot.mk (@TotalMarkingOrbit R k S Z) ρ : TotalModuli S Z) ∈ σ ∧
      totalImageState S ρ = G.val

private theorem mixedFR_representation_eq_of_generators
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    {ρ η : TotalRepresentation S Z}
    (h : ∀ i, ρ.val.2.hom (b i) = η.val.2.hom (b i)) : ρ = η := by
  have hR : ρ.val.2 = η.val.2 := by
    have hHom : ρ.val.2.hom = η.val.2.hom := by
      apply MonoidHom.ext
      intro g
      have hg : g ∈ Subgroup.closure (range b) := by rw [hb]; exact Subgroup.mem_top _
      exact Subgroup.closure_induction
        (fun _ he => by obtain ⟨i, rfl⟩ := he; exact h i)
        (by simp only [map_one])
        (fun x y _ _ hx hy => by rw [map_mul, map_mul, hx, hy])
        (fun x _ hx => by rw [map_inv, map_inv, hx]) hg
    have hExt (a b : FN.Representation R) (h : a.hom = b.hom) : a = b := by
      cases a
      cases b
      congr
    exact hExt _ _ hHom
  have hLength : ρ.val.1 = η.val.1 := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ Z
    · exact ((ρ.val.1.property i).1 hi).trans (((η.val.1.property i).1 hi).symm)
    · have hρ := ρ.property.boundary_length i ((ρ.val.1.property i).2 hi)
      have hη := η.property.boundary_length i ((η.val.1.property i).2 hi)
      rw [hR] at hρ
      exact hρ.symm.trans hη
  exact Subtype.ext (Prod.ext hLength hR)

private theorem chabauty_t0Space : T0Space SubgroupState := by
  apply (t0Space_iff_inseparable _).mpr
  intro G H h
  have hLe (U V : SubgroupState) (hUV : Inseparable U V) : U.group ≤ V.group := by
    intro x hx
    by_contra hV
    let B := (V.group : Set PSL2)ᶜ
    have hO : IsOpen (hit B) :=
      TopologicalSpace.isOpen_generateFrom_of_mem
        (Or.inl ⟨B, V.closedGroup.isClosed'.isOpen_compl, rfl⟩)
    have hHit : U ∈ hit B := ⟨x, hx, hV⟩
    obtain ⟨y, hy, hy'⟩ := (inseparable_iff_forall_isOpen.mp hUV _ hO).mp hHit
    exact hy' hy
  exact states_eq_of_groups_eq _ _ (le_antisymm (hLe G H h) (hLe H G h.symm))

/-- Borel detection of the actual mixed unmarked screen for a finitely
generated reference. Lusin--Souslin is used on the marked evaluation
code, so no Borel marking selector or unbounded existential projection
is being assumed. -/
theorem measurableSet_groupInFrickeScreen
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (σ : Set (TotalModuli S Z)) (hσ : MeasurableSet σ) :
    MeasurableSet {G : SurfaceGroup | groupInFrickeScreen S Z σ G} := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  let : T0Space SubgroupState := chabauty_t0Space
  let : StandardBorelSpace (TotalRepresentation S Z) :=
    WP.V5.Local.WeilPetersson.Classical.raw_fricke_standard_borel S Z
  let f (ρ : TotalRepresentation S Z) : SubgroupState × (Fin m → PSL2) :=
    (totalImageState S ρ, fun i => ρ.val.2.hom (b i))
  have hfM : Measurable f := (measurable_totalImageState S Z).prodMk
    (Measurable.of_eval fun i => (continuous_total_holonomy_eval S Z (b i)).measurable)
  have hfInj : Function.Injective f := by
    intro ρ η h
    exact mixedFR_representation_eq_of_generators S Z b hb
      (fun i => congrArg (fun q : SubgroupState × (Fin m → PSL2) => q.2 i) h)
  let Q (ρ : TotalRepresentation S Z) : TotalModuli S Z := Quot.mk _ ρ
  have hQcont : Continuous Q := continuous_quot_mk
  have hQ : Measurable Q := hQcont.measurable
  let A := f '' (Q ⁻¹' σ)
  have hA : MeasurableSet A := (hfM.measurableEmbedding hfInj).measurableSet_image.mpr
    (hσ.preimage hQ)
  let F (p : SurfaceGroup × (Fin m → PSL2)) : SubgroupState × (Fin m → PSL2) := (p.1.val, p.2)
  have hFM : Measurable F := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hEvent := measurableSet_exists_deckTuple m id measurable_id (F ⁻¹' A) (hA.preimage hFM)
  have he : {G : SurfaceGroup | groupInFrickeScreen S Z σ G} =
      {G : SurfaceGroup | ∃ b' : Fin m → PSL2, (∀ i, b' i ∈ G.val.group) ∧
        (G, b') ∈ F ⁻¹' A} := by
    ext G
    constructor
    · rintro ⟨ρ, hρ, hG⟩
      refine ⟨fun i => ρ.val.2.hom (b i), ?_, ⟨ρ, hρ, Prod.ext hG rfl⟩⟩
      intro i
      rw [← hG]
      exact ⟨b i, rfl⟩
    · rintro ⟨b', _, ρ, hρ, he⟩
      exact ⟨ρ, hρ, congrArg Prod.fst he⟩
  rw [he]
  exact hEvent

/-- The screen membership is jointly Borel on the actual lifted waist
side and varies with the same group as the area and cusp tests. -/
theorem measurableSet_waistSideInFrickeScreen
    {m : ℕ} (b : Fin m → Deck R.val) (hb : Subgroup.closure (range b) = ⊤)
    (σ : Set (TotalModuli S Z)) (hσ : MeasurableSet σ) :
    MeasurableSet {p : WaistSideRoot | groupInFrickeScreen S Z σ (waistSideGroup p)} :=
  (measurableSet_groupInFrickeScreen S Z b hb σ hσ).preimage measurable_waistSideGroup

end WP.V5.Local.ConformalWitness.ScreenedFiniteCap

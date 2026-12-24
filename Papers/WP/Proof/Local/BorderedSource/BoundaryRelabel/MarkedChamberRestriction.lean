import Papers.WP.Proof.Local.CoreMarking.Marking
import Papers.WP.Proof.Local.BorderedWP.Representations

/-! The original chamber inclusion restricts the literal marked
holonomy continuously and preserves its equivariant plane marking. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.CoreMarking

/-- Precompose the actual homomorphism with the original chamber deck
inclusion, in its fixed cofinite reference marking. -/
def restrictMarkedHolonomy {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) (rho : Representation R) :
    Representation S :=
  ⟨rho.hom.comp inclusion⟩

theorem continuous_restrictMarkedHolonomy {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) :
    Continuous (restrictMarkedHolonomy inclusion) := by
  apply continuous_induced_rng.mpr
  apply continuous_pi
  intro b
  exact (continuous_apply (inclusion b)).comp continuous_induced_dom

theorem restrictMarkedHolonomy_faithful {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) (hI : Injective inclusion)
    (rho : Representation R) (hR : Injective rho.hom) :
    Injective (restrictMarkedHolonomy inclusion rho).hom :=
  hR.comp hI

theorem restrictMarkedHolonomy_conjugate {R S : CofiniteSurfaceGroup}
    (inclusion : Deck S.val →* Deck R.val) {rho tau : Representation R}
    (h : RepresentationConjugate rho tau) :
    RepresentationConjugate (restrictMarkedHolonomy inclusion rho)
      (restrictMarkedHolonomy inclusion tau) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p,fun b => hp (inclusion b)⟩

/-- The literal original marked chamber subgroup embeds in the actual
reference deck group by the chamber marking followed by inclusion. -/
def markedChamberDeckEmbedding {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup}
    {a k : ℕ} {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a}
    {B : BoundarySystem Γ k} (M : CoreMarking S Γ P Q B)
    (hSub : Deck Γ ≤ Deck R.val) : Deck S.val →* Deck R.val :=
  (Subgroup.inclusion hSub).comp M.equivalence.toMonoidHom

theorem markedChamberDeckEmbedding_injective
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup}
    {a k : ℕ} {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a}
    {B : BoundarySystem Γ k} (M : CoreMarking S Γ P Q B)
    (hSub : Deck Γ ≤ Deck R.val) : Injective (markedChamberDeckEmbedding (R := R) M hSub) := by
  intro x y h
  apply M.equivalence.injective
  apply Subtype.ext
  exact congrArg (fun d : Deck R.val => (d : PSL2)) h

/-- The fixed local reference lift and the actual global marking lift
compose to give an orientation-compatible marking of the restricted holonomy. -/
theorem markedChamber_restriction_hasGeometricMarking
    {R S : CofiniteSurfaceGroup} {Γ : SurfaceGroup}
    {a k : ℕ} {P : PeripheralSystem S.val (a+k)} {Q : PeripheralSystem Γ a}
    {B : BoundarySystem Γ k} (M : CoreMarking S Γ P Q B)
    (hSub : Deck Γ ≤ Deck R.val) (rho : Representation R) (hR : HasGeometricMarking R rho) :
    HasGeometricMarking S (restrictMarkedHolonomy (markedChamberDeckEmbedding (R := R) M hSub) rho) := by
  obtain ⟨f,hf,hEq⟩ := hR
  obtain ⟨J,hJ₀,hJ₁,hJ,hJi⟩ := M.oriented
  obtain ⟨T,hT₀,hT₁,hT,hTi⟩ := hf
  refine ⟨M.plane.trans f,⟨fun t => (J t).trans (T t),?_,?_,
    hT.comp (continuous_fst.prodMk hJ),hJi.comp (continuous_fst.prodMk hTi)⟩,?_⟩
  · change (J ⟨0,by norm_num⟩).trans (T ⟨0,by norm_num⟩) = Homeomorph.refl ℍ
    rw [hJ₀,hT₀]
    rfl
  · change (J ⟨1,by norm_num⟩).trans (T ⟨1,by norm_num⟩) = M.plane.trans f
    rw [hJ₁,hT₁]
  · intro b z
    let d := markedChamberDeckEmbedding (R := R) M hSub b
    change f (M.plane ((b : PSL2) • z)) = rho.hom d • f (M.plane z)
    rw [M.equivariant]
    exact hEq d (M.plane z)

/-- A family whose restricted homomorphisms lie on the literal mixed
slice descends continuously by the original PSL conjugacy relation. -/
def restrictMixedMarkedClass
    {R S : CofiniteSurfaceGroup} {n m : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    {L : Fin n → ℝ} {M : Fin m → ℝ}
    (inclusion : Deck S.val →* Deck R.val)
    (hAdmissible : ∀ rho : BorderedWP.MarkedRepresentation P L,
      BorderedWP.MixedAdmissible Q M (restrictMarkedHolonomy inclusion rho.val)) :
    BorderedWP.MarkedClass P L → BorderedWP.MarkedClass Q M :=
  Quot.map (fun rho => ⟨restrictMarkedHolonomy inclusion rho.val,hAdmissible rho⟩)
    (fun _ _ h => restrictMarkedHolonomy_conjugate inclusion h)

theorem continuous_restrictMixedMarkedClass
    {R S : CofiniteSurfaceGroup} {n m : ℕ}
    {P : PeripheralSystem R.val n} {Q : PeripheralSystem S.val m}
    {L : Fin n → ℝ} {M : Fin m → ℝ}
    (inclusion : Deck S.val →* Deck R.val)
    (hAdmissible : ∀ rho : BorderedWP.MarkedRepresentation P L,
      BorderedWP.MixedAdmissible Q M (restrictMarkedHolonomy inclusion rho.val)) :
    Continuous (restrictMixedMarkedClass inclusion hAdmissible) := by
  apply continuous_quot_map
  exact ((continuous_restrictMarkedHolonomy inclusion).comp continuous_subtype_val).subtype_mk _

#print axioms continuous_restrictMarkedHolonomy
#print axioms markedChamberDeckEmbedding_injective
#print axioms markedChamber_restriction_hasGeometricMarking
#print axioms continuous_restrictMixedMarkedClass

end WP.V5.BoundaryRelabelProposal

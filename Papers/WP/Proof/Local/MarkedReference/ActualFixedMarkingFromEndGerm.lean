import Papers.WP.Proof.Local.MarkedReference.ActualEndDeckTransport
import Papers.WP.Proof.Local.MarkedReference.ActualTargetEndLabels
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.FilledCuspDeckTransport
import Papers.WP.Proof.Local.BorderedSource.ReferenceCurveStabilizer

/-! From a common oriented quotient germ and a genuine end correspondence,
recover the prescribed deck classes, including the physical target ends. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open Set Filter Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.MarkedReference

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.Joint WP.V5.Local.CoreMarking WP.V5.Local.CoreEnds
open WP.V5.Local.BorderedSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.ActualCuspCountProof
open PrimitiveAxisBridge FiniteCut PhysicalCuspLabels
open WP.V5.Task2.CriticalMoving.Joint (lift_action)

variable (Γ : SurfaceGroup) (l : SL2Lift (Deck Γ))
variable (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
variable (F : Finset (Classes.Primitive Δ))
variable (hs : ∀ c ∈ F, Set.InjOn
  (OrbitSurface.projection Δ ∘ (Classes.representative Δ c).axis)
  (Ico 0 (Classes.length Δ c)))
variable (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace Δ c) (Classes.trace Δ d))
variable (z : ℍ) (hz : z ∈ cutOpen Δ F)
variable (hD : pieceGroup Δ F z = l.group)
variable (hC : pieceDomain Δ F z = CoreCover.coreDomain (Deck Γ))
variable {a k : ℕ} (Q : PeripheralSystem Γ a) (B : BoundarySystem Γ k)
variable (R : CofiniteSurfaceGroup) (r : SL2Lift (Deck R.val))
variable [DiscreteTopology r.group] [IsCancelSMul r.group ℍ]
variable (P : PeripheralSystem R.val (a+k))
variable (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1 / 4)

local notation "D" => pieceGroup Δ F z
local notation "J" => markedIndex Δ F z
local notation "G" => r.group
local notation "S" => actualClosedCuspCylinders G d hd0 hd1

private theorem original_matrix_conjugacy_gives_label
    {H : Subgroup SL(2,ℝ)} {T : SurfaceGroup} (e : H ≃* Deck T) {u v : H}
    (h : ∃ b : H, u = b * v * b⁻¹ ∨ u = b * v⁻¹ * b⁻¹) :
    pslConjugateOrInverse (e u) (e v) := by
  apply pslConjugateOrInverse_equivalence.symm
  obtain ⟨b,hb | hb⟩ := h
  · exact ⟨e b,Or.inl (by simpa only [map_mul,map_inv] using congrArg e hb)⟩
  · exact ⟨e b,Or.inr (by simpa only [map_mul,map_inv] using congrArg e hb)⟩

include l hD hC in
/-- The original fixed-reference marking follows from an actual end
bijection and a quotient homeomorphism with the common local identity
germ. The consumer uses the actual reference cusp permutation, and the
exact target primitive class for every prescribed label. -/
theorem actual_fixed_marking_of_end_germ
    (ε : ParabolicCuspClass G ≃ J) (h : OrbitSurface G ≃ₜ OrbitSurface D) (x : ℍ)
    (hx : ∀ᶠ y in 𝓝 x, OrbitSurface.projection D y = h (OrbitSurface.projection G y))
    (hEnds : ∀ c, ∃ t : ℝ, ∀ p : (S).ends c, t ≤ (((S).chart c) p).1.val →
      h p.val ∈ actualTargetClosedEndSets Δ F hs hd z hz (ε c)) :
    Nonempty (CoreMarking R Γ P Q B) := by
  let target := actualTargetEndLabels Δ F z Γ l hD hC Q B
  let source := peripheralCuspClassEquiv R.val r P
  let σ : Equiv.Perm (Fin (a+k)) := target.trans (ε.symm.trans source.symm)
  have hσ (j : Fin (a+k)) : ε (source (σ j)) = target j := by
    change ε (source (source.symm (ε.symm (target j)))) = _
    rw [source.apply_symm_apply,ε.apply_symm_apply]
  obtain ⟨H,f,hNear,hOld,hNew⟩ :=
    exists_reference_filled_homeomorph_permuting_peripheral_labels P r σ (OrbitSurface.projection G x)
  obtain ⟨L,A,_,hLNear,hL,hA⟩ := original_SL_quotients_homeomorph_lift_of_common_local_id
    G D h x hx
  obtain ⟨N,β,_,hNNear,hN,hβ⟩ := original_SL_quotient_homeomorph_lift_of_local_id G f x hNear
  let m := coherentLiftOnEqualSubgroup l D hD
  let e := r.equivalence.symm.trans (β.trans (A.trans m.equivalence))
  let n := N.trans L
  have hnNear : ∀ᶠ y in 𝓝 x, n y = y := by
    filter_upwards [hNNear,hLNear] with y hNy hLy
    change L (N y) = y
    rw [hNy,hLy]
  have hPoint (j : Fin (a+k)) :
      pslConjugateOrInverse (e (P.generator j))
        (actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (target j)).generator := by
    let p₀ := peripheralPrimitive R.val r P j
    let p₁ := peripheralPrimitive R.val r P (σ j)
    let c := source (σ j)
    let p₂ := cuspClassPrimitive G c
    let dT := actualMarkedCoreEnd Δ F hs hd z hz Γ l hD hC (target j)
    let f₁ := A.trans m.equivalence
    have h₀ := lift_transports_filled_cusp_generator G G H f hOld N β hN hβ p₀ p₁ (hNew j)
    have h₁ : pslConjugateOrInverse (f₁ (β p₀.val)) (f₁ p₁.val) :=
      original_matrix_conjugacy_gives_label f₁ h₀
    have hCusp : Quotient.mk (parabolicCuspSetoid G) p₂ =
        Quotient.mk (parabolicCuspSetoid G) p₁ := Quotient.out_eq c
    have h₂ : pslConjugateOrInverse (f₁ p₁.val) (f₁ p₂.val) :=
      original_matrix_conjugacy_gives_label f₁ ((parabolicCuspClass_eq_iff G p₂ p₁).mp hCusp)
    obtain ⟨t,ht⟩ := hEnds c
    have h₃ := lift_transports_actual_closed_end_generator G d hd0 hd1 c Δ F hs hd z hz
      (ε c) h L A hL hA t ht
    have hGen : dT.generator = m.equivalence (markedEndDeck Δ F hs hd z hz (ε c)) := by
      rw [hσ j]
      exact actualMarkedCoreEnd_generator Δ F hs hd z hz Γ l hD hC (target j)
    have h₄ : pslConjugateOrInverse (f₁ p₂.val) dT.generator := by
      rw [hGen]
      exact original_matrix_conjugacy_gives_label m.equivalence h₃
    exact pslConjugateOrInverse_equivalence.trans h₁
      (pslConjugateOrInverse_equivalence.trans h₂ h₄)
  have hLabels := actualTargetEndLabels_generators Δ F hs hd z hz Γ l hD hC Q B
  refine ⟨{
    equivalence := e
    plane := n
    oriented := WP.Topology.PlaneIsotopy.isotopicToIdentity_of_eventuallyEq n x hnNear
    equivariant := ?_
    cusp_labels := fun i => pslConjugateOrInverse_equivalence.trans (hPoint (Fin.castAdd k i)) (hLabels.1 i)
    boundary_labels := fun i => pslConjugateOrInverse_equivalence.trans (hPoint (Fin.natAdd a i)) (hLabels.2 i)}⟩
  intro γ y
  let u := r.equivalence.symm γ
  have hin : (γ : PSL2) • y = (u : SL(2,ℝ)) • y := by
    simpa only [u,MulEquiv.apply_symm_apply] using lift_action R.val r u y
  change L (N ((γ : PSL2) • y)) = (m.equivalence (A (β u)) : PSL2) • L (N y)
  rw [hin,lift_action Γ m]
  change L (N (u • y)) = A (β u) • L (N y)
  rw [hβ,hA]

end WP.V5.Local.MarkedReference

import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalRigid

/-! A marking class stabilizing a rigid pair has a unique based representative. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Local WP.V5.Local.CoreCover WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.BorderedWP WP.V5.Local.BasedCarrier WP.V5.Local.Joint
open WP.V5.Stage1.FGCore WP.V5.Stage1.CoherentLift WP.V5.Stage1.DisjointCarriers
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicThin WP.Geometry.HyperbolicCusps WP.Geometry.HyperbolicDirichlet
open WP.Geometry.HyperbolicBoundary WP.Geometry.HyperbolicModel.Axial
open WP.V5.Local.CoreEndsDictionary WP.V5.Spectral.QuotientConjugacyProof

variable {R : CofiniteSurfaceGroup} {n : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}
  (ρ : MarkedRepresentation P L)

local notation "Γ" => markedImage ρ
local notation "C" => coreDomain (Deck (Γ))
open WP.V5.Stage1.FermiCollar
open WP.V5.Local.CoreSL WP.V5.Local.WeilPetersson
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open scoped ENNReal

variable (l : SL2Lift (Deck (markedImage ρ)))
local notation "hG" => core_invariant (Deck (Γ)) l
open WP.Geometry.HyperbolicCollar
local notation "δ" => mixedFrickeNativeDeckEquiv ρ l
open WP.V5.Local.Statements
variable (hL : ∀ i, 0 < L i) (i : Fin n)
open WP.V5.GenuineChildCut


open WP.V5.Local.FullWordCut

namespace OrderTrace

variable {g : ℕ} {D : ReferencePants R P g} (F : BorderedWP.ClassicalFNCoordinates D L)

variable (o : ℍ) (ho : o ∈ interior (coreDomain (Deck (BorderedWP.markedImage ρ))))

variable {a b c : Deck R.val}

variable {A B : BoundaryWall (coreDomain (Deck (BorderedWP.markedImage ρ)))}

open WP.V5.Local.WPSource BasedPair
variable (M : GeometricMarkingGroup P)
local notation "π" => mappingClassOf P M

def fixes (a b : Deck R.val) : Subgroup M.geometricAut where
  carrier := {φ | φ.val a = a ∧ φ.val b = b}
  one_mem' := ⟨rfl,rfl⟩
  mul_mem' := by
    intro φ ψ h k
    change φ.val (ψ.val a) = a ∧ φ.val (ψ.val b) = b
    rw [k.1,k.2]
    exact h
  inv_mem' := by
    intro φ h
    exact ⟨φ.val.symm_apply_eq.mpr h.1.symm,φ.val.symm_apply_eq.mpr h.2.symm⟩

theorem lift_pair {u : MappingClass P M} {f : Deck R.val}
    (hu : u • label a b = label c f) :
    ∃ φ : M.geometricAut, π φ = u ∧ φ.val a = c ∧ φ.val b = f := by
  let _ := M.inner_normal
  have hs : Function.Surjective (π) := QuotientGroup.mk'_surjective M.inner
  obtain ⟨ψ,rfl⟩ := hs u
  rw [smul_label] at hu
  obtain ⟨d,hd,hd'⟩ := label_eq.mp hu
  let v : M.geometricAut := ⟨MulAut.conj d,M.all_inner _⟩
  have hh : π v = 1 :=
    (QuotientGroup.eq_one_iff v).mpr ((M.inner_mem v).mpr ⟨_,rfl⟩)
  exact ⟨v * ψ,by rw [map_mul,hh,one_mul],hd.symm,hd'.symm⟩

theorem based_eq (h : Rigid a b) {φ ψ : M.geometricAut} (hu : π φ = π ψ)
    (ha : φ.val a = ψ.val a) (hb : φ.val b = ψ.val b) : φ = ψ := by
  let _ := M.inner_normal
  have he : φ⁻¹ * ψ ∈ M.inner := QuotientGroup.eq.mp hu
  obtain ⟨d,hd⟩ := (M.inner_mem _).mp he
  have hf (v : Deck R.val) (hv : φ.val v = ψ.val v) : d * v * d⁻¹ = v := by
    change MulAut.conj d v = v
    rw [← hd]
    change φ.val.symm (ψ.val v) = v
    rw [← hv,MulEquiv.symm_apply_apply]
  rw [h d (hf a ha) (hf b hb)] at hd
  apply inv_mul_eq_one.mp
  exact Subtype.ext (hd.trans (map_one _))

theorem lift_unique (h : Rigid a b) {u : MappingClass P M} {f : Deck R.val}
    (hu : u • label a b = label c f) :
    ∃! φ : M.geometricAut, π φ = u ∧ φ.val a = c ∧ φ.val b = f := by
  obtain ⟨φ,h₁,h₂,h₃⟩ := lift_pair M hu
  exact ⟨φ,⟨h₁,h₂,h₃⟩,fun ψ k => based_eq M h (k.1.trans h₁.symm)
    (k.2.1.trans h₂.symm) (k.2.2.trans h₃.symm)⟩

theorem fixes_map (a b : Deck R.val) :
    (fixes M a b).map (π) = MulAction.stabilizer (MappingClass P M) (label a b) := by
  ext u
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · rintro ⟨φ,hφ,rfl⟩
    rw [smul_label,hφ.1,hφ.2]
  intro hu
  obtain ⟨φ,hφ,h₁,h₂⟩ := lift_pair M hu
  exact ⟨φ,⟨h₁,h₂⟩,hφ⟩

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal

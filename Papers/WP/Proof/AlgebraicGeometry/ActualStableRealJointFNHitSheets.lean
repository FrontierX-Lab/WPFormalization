import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointFNRecognition

/-! All supported isomorphisms, with the original complex chart points unchanged. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open WP.Geometry.Cohomology Filter
open scoped Topology ContDiff ENNReal

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

open ComplexEtale MeasureTheory WP.External.TopPairing WP.External
open OpenSmoothChartArrows WP.V5.GenuineChildCut Set

variable {g n : ℕ} (hr : 2 < 2 * g + n)

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Statements WP.V5.Local.Representation
open WP.V5.Local.Joint
namespace Physical

local notation "V" => RealModel (WP.dimension g n)

variable {G : CofiniteSurfaceGroup} {P : PeripheralSystem G.val n}
  {D : ReferencePants G P g} {L : Fin n → ℝ} (F : BorderedWP.ClassicalFNCoordinates D L)


variable {M : WPSource.GeometricMarkingGroup P}
  {C : BorderedWP.InversePrecompositionAction P L M}
  {ν : Measure (BorderedWP.Moduli P L)} (O : BorderedWP.OrbifoldMeasureCharts P F M C ν)


variable (a : ℕ) (π : RealModel (WP.dimension g n) → BorderedWP.Moduli P L)
  (α : RealModel (WP.dimension g n) → Alt (WP.dimension g n) 2)

local notation "H" => BorderedWP.actualStabilizer P L C (O.centre a)
local notation "B" => Branch (region F O a) (quotient F) π

namespace Refinement

variable {F O a π α} {K : Set (RealModel (WP.dimension g n))}
    (R : Refinement F O a π α K)

open Pieces

variable (w : Pieces.Cutoff (domains hr))
  (Y : Object g n) (x : BorderedWP.MarkedClass P L)
  (e : BorderedWP.actualStabilizer P L C x ≃ (Y ⟶ Y))

variable (hK : K ⊆ w.realSupport) (h : Recognizes hr π w K Y x)
  {i : Index (families hr)} {z : Model (WP.dimension g n)}
  (b : (domains hr).curve i z ⟶ Y)

def send (r : Arrivals hr w Y K) : (domains hr).Sheets i w.target z w.support :=
  ⟨⟨complexify _ r.1.val,hK r.1.property⟩,b ≫ r.2⟩

include h in
theorem send_bijective :
    Function.Bijective (send hr w Y hK b) := by
  constructor
  · rintro ⟨y,f⟩ ⟨y',f'⟩ he
    have hy : complexify _ y.val = complexify _ y'.val :=
      congrArg (fun s => s.1.val) he
    obtain rfl : y = y' := Subtype.ext ((complexify _).injective hy)
    have hf : b ≫ f = b ≫ f' := eq_of_heq (Sigma.mk.inj he).2
    obtain rfl : f = f' := (cancel_epi b).mp hf
    rfl
  rintro ⟨⟨v,hv⟩,f⟩
  obtain ⟨y,rfl⟩ := (complexify _).surjective v
  have hy := ((h y hv).mp ⟨Groupoid.inv b ≫ f⟩).1
  refine ⟨⟨⟨y,hy⟩, Groupoid.inv b ≫ f⟩,?_⟩
  exact Sigma.ext rfl (heq_of_eq (by simp [send]))

variable {u : RealModel (WP.dimension g n) → ℝ}
  (hu : ∀ᵐ y : RealModel (WP.dimension g n), π y ∈ quotient F '' region F O a →
    u y ≠ 0 → y ∈ K)
  (hx : x ∈ O.domain a)

include e h hx b hK in
theorem hit_sheets :
    ∃ f : Hits (R.tiles hu) (coords F x) ≃ (domains hr).Sheets i w.target z w.support,
      ∀ t, complexify _ (read (R.tiles hu) (coords F x) t) = (f t).1.val := by
  let E := R.hitEquiv hu hx
  let J := R.identify hr w Y x e hK h
  let A := Equiv.ofBijective _ (send_bijective hr w Y x hK h b)
  refine ⟨E.symm.trans (J.trans A),?_⟩
  intro t
  obtain ⟨s,rfl⟩ := E.surjective t
  rw [Equiv.trans_apply,E.symm_apply_apply]
  exact congrArg (complexify _) (R.asHit_read hu hx s)

end Refinement

end Physical

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint

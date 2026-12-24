import Papers.WP.Proof.Topology.Annulus.PunctureDetector

noncomputable section
open Set
open WP.External.ShortLoopStraighteningGeometry

namespace WP.Topology.SimpleLoopPrimitive

/-- Every continuous simple essential closed loop in the actual punctured
complex plane represents an element of its based fundamental group that has
no proper positive-power root. Simplicity is the original Ico injectivity. -/
theorem simple_essential_primitive (f : ClosedLoop PuncturedPlane)
    (hsimple : f.Simple) (hessential : basedClass f ≠ 1) : IsPrimitiveClass f := by
  obtain ⟨E,hE⟩ := exists_jordan_extension f hsimple
  have hq := puncture_inside_of_essential f E hE hessential
  apply primitive_of_map (loopDetector E hq) f
  have he : mapLoop (loopDetector E hq) f = standardAddLoop :=
    mapLoop_eq_of_pointwise f (loopDetector E hq) standardAddLoop
      (loopDetector_on_loop f E hE hq)
  rw [he]
  exact standardAddLoop_primitive

/-- The exact non-proper-power statement consumed by the actual cyclic-cover
reduction, with the fundamental group based at the original loop's start. -/
theorem no_proper_power_of_simple_essential (f : ClosedLoop {z : ℂ // z ≠ 0})
    (hsimple : f.Simple) (hessential : basedClass f ≠ 1)
    (d : FundamentalGroup {z : ℂ // z ≠ 0} (f.map 0)) (m : ℕ) (hm : 2 ≤ m) :
    d^m ≠ basedClass f := simple_essential_primitive f hsimple hessential d m hm

end WP.Topology.SimpleLoopPrimitive

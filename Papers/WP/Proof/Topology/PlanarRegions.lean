import Papers.WP.Proof.Topology.PlanarNestedAnnulus

noncomputable section

namespace WP.Topology.PlanarRegions

/-- The two exact planar-region fields jointly realized on the existing
`DiskBoundedBy` objects. Both components are proved without any extra
mathematical interface parameter. -/
def classics : WP.External.PlanarRegionGeometry.PlanarRegionClassics where
  punctured_disk := WP.Topology.PuncturedDisk.punctured_disk
  nested_annulus := WP.Topology.PlanarNestedAnnulus.nested_annulus

end WP.Topology.PlanarRegions

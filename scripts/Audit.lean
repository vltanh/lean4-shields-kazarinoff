module

public import Lean.Elab.Command

import all ShieldsKazarinoff
import all ShieldsKazarinoff.Angular
import all ShieldsKazarinoff.AngularBasic
import all ShieldsKazarinoff.AngularBoundary
import all ShieldsKazarinoff.AngularFeasible
import all ShieldsKazarinoff.AngularGeneral
import all ShieldsKazarinoff.AngularGeneralBoundary
import all ShieldsKazarinoff.AngularGeneralFinite
import all ShieldsKazarinoff.AngularGeneralVariation
import all ShieldsKazarinoff.AngularJet
import all ShieldsKazarinoff.AngularStrict
import all ShieldsKazarinoff.AngularVariation
import all ShieldsKazarinoff.CentroidEdges
import all ShieldsKazarinoff.CentroidFacets
import all ShieldsKazarinoff.Common
import all ShieldsKazarinoff.CommonGeometry
import all ShieldsKazarinoff.Deficit
import all ShieldsKazarinoff.DeficitBox
import all ShieldsKazarinoff.DeficitCritical
import all ShieldsKazarinoff.DeficitData
import all ShieldsKazarinoff.DeficitExceptional
import all ShieldsKazarinoff.DeficitFaces
import all ShieldsKazarinoff.DeficitGram
import all ShieldsKazarinoff.DeficitInterior
import all ShieldsKazarinoff.DeficitLift
import all ShieldsKazarinoff.DeficitLower
import all ShieldsKazarinoff.DeficitOneUpper
import all ShieldsKazarinoff.DeficitOptimization
import all ShieldsKazarinoff.DeficitPair
import all ShieldsKazarinoff.DeficitPolynomial
import all ShieldsKazarinoff.DeficitScalar
import all ShieldsKazarinoff.DeficitSymmetry
import all ShieldsKazarinoff.DeficitTwoUpper
import all ShieldsKazarinoff.EdgeFaceTransferAlgebra
import all ShieldsKazarinoff.EnclosingTrianglePolynomial
import all ShieldsKazarinoff.FiniteGeometry
import all ShieldsKazarinoff.FinitePairs
import all ShieldsKazarinoff.FinitePairsGeneral
import all ShieldsKazarinoff.FiveHalvesAngleCertificates
import all ShieldsKazarinoff.HalfspaceBounds
import all ShieldsKazarinoff.Hlawka
import all ShieldsKazarinoff.Main
import all ShieldsKazarinoff.MedianBalance
import all ShieldsKazarinoff.MedianEquality
import all ShieldsKazarinoff.MedianEqualityDimension
import all ShieldsKazarinoff.MedianEqualityFaces
import all ShieldsKazarinoff.MedianEqualityFinite
import all ShieldsKazarinoff.MedianEqualitySaturation
import all ShieldsKazarinoff.MedianFaces
import all ShieldsKazarinoff.MedianHierarchy
import all ShieldsKazarinoff.MedianRegular
import all ShieldsKazarinoff.MedianSampling
import all ShieldsKazarinoff.MedianSharpness
import all ShieldsKazarinoff.NearAntipodalFiveHalves
import all ShieldsKazarinoff.NineQuartersCompact
import all ShieldsKazarinoff.NineQuartersCuts
import all ShieldsKazarinoff.NineQuartersGeometry
import all ShieldsKazarinoff.NineQuartersPointwise
import all ShieldsKazarinoff.NineQuartersStrictCuts
import all ShieldsKazarinoff.NineQuartersZeroWeight
import all ShieldsKazarinoff.OptimalEdgeFace
import all ShieldsKazarinoff.OptimalEdgeFaceSharpness
import all ShieldsKazarinoff.OptimalEdgeFaceSharpnessBoundary
import all ShieldsKazarinoff.OptimalEdgeFaceStrict
import all ShieldsKazarinoff.Planes
import all ShieldsKazarinoff.PlanesAlgebra
import all ShieldsKazarinoff.PlanesBall
import all ShieldsKazarinoff.PlanesCircle
import all ShieldsKazarinoff.PlanesCone
import all ShieldsKazarinoff.PlanesCoordinates
import all ShieldsKazarinoff.PlanesDual
import all ShieldsKazarinoff.PlanesFrame
import all ShieldsKazarinoff.PlanesRadial
import all ShieldsKazarinoff.PlanesRepair
import all ShieldsKazarinoff.PlanesSelection
import all ShieldsKazarinoff.PlanesSphere
import all ShieldsKazarinoff.PlanesTwoSupport
import all ShieldsKazarinoff.ReciprocalCutAlgebra
import all ShieldsKazarinoff.SegmentBounds
import all ShieldsKazarinoff.Sharpness
import all ShieldsKazarinoff.Shields
import all ShieldsKazarinoff.ShieldsFacetBounds
import all ShieldsKazarinoff.ShieldsFacetGeneral
import all ShieldsKazarinoff.ShieldsFacetGeneralBoundary
import all ShieldsKazarinoff.ShieldsFacetGeometry
import all ShieldsKazarinoff.ShieldsFacetHeight
import all ShieldsKazarinoff.ShieldsFacetIndexing
import all ShieldsKazarinoff.ShieldsFacetNineQuarters
import all ShieldsKazarinoff.ShieldsFacetRefinement
import all ShieldsKazarinoff.ShieldsGeneral
import all ShieldsKazarinoff.ShieldsVertexEdge
import all ShieldsKazarinoff.ShieldsVertexGeneral
import all ShieldsKazarinoff.ShieldsVertexGeneralSharpness
import all ShieldsKazarinoff.ShieldsVertexSharpness
import all ShieldsKazarinoff.SimplexGeneralCoordinates
import all ShieldsKazarinoff.SimplexGeneralGeometry
import all ShieldsKazarinoff.SimplexGeneralProjection
import all ShieldsKazarinoff.SupportThreeScalarAlgebra
import all ShieldsKazarinoff.Transfer
import all ShieldsKazarinoff.TransferAlgebra
import all ShieldsKazarinoff.TransferBoundary
import all ShieldsKazarinoff.TransferCentroid
import all ShieldsKazarinoff.TransferCoplanar
import all ShieldsKazarinoff.TransferGramSupport
import all ShieldsKazarinoff.TransferProjection
import all ShieldsKazarinoff.TransferStationary
import all ShieldsKazarinoff.TransferStrata
import all ShieldsKazarinoff.TransferSupport
import all ShieldsKazarinoff.TransferSupportCore
import all ShieldsKazarinoff.TransferTriangle
import all Palomar.Solution

/-! # Axiom audit for the library and the Comparator solution -/

open Lean Elab Command

elab "#audit_axioms" : command => do
  let env ← getEnv
  let permitted := [``propext, ``Quot.sound, ``Classical.choice]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`ShieldsKazarinoff).isPrefixOf name || name == `Palomar.Solution then
      for declaration in data.constNames do
        let axioms ← liftCoreM (collectAxioms declaration)
        let additional := axioms.filter (fun name => !permitted.contains name)
        unless additional.isEmpty do
          logError m!"{declaration} depends on {additional}"
  logInfo "Axiom audit completed."

#audit_axioms

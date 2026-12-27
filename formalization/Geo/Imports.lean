import LocalLink
import Historical
import Exponent
import Fwd.Forward
import Fwd.Degree
import Excision.MayerVietoris
set_option pp.fullNames true
set_option pp.deepTerms true
set_option pp.deepTerms.threshold 1000000
set_option pp.maxSteps 10000000
#print Fwd.LinkMetric
#print axioms Fwd.LinkMetric
#print Fwd.GeometricDegree
#print axioms Fwd.GeometricDegree
#print Fwd.Warp.Input
#print axioms Fwd.Warp.Input
#print P3.Intrinsic
#print axioms P3.Intrinsic
#print P3.Point
#print axioms P3.Point
#check @Fwd.coneDictionary
#print axioms Fwd.coneDictionary
#check @Fwd.realize
#print axioms Fwd.realize
#check @Fwd.attainment
#print axioms Fwd.attainment
#check @Fwd.degree
#print axioms Fwd.degree
#check @P3.localCone
#print axioms P3.localCone
#check @P3.localLink
#print axioms P3.localLink
#check @P3.historical
#print axioms P3.historical

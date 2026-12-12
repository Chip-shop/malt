#ifndef UTILS_H
#define UTILS_H

#include <iostream>
#include <string>


enum SignalType{
    BOOLEAN = 0,
    BITS = 1,
    DOUBLE = 2 ,
    UNKNOWNSINGALTYPES = 3
};

enum BitType{
    ZERO,
    ONE,
    X,
    Z
};

//matain the signal information, to convert all other signal types to this format
struct Signal{
    std::string name;
    std::string moduleName;
    SignalType type;
    int lindex;
    int rindex;
    bool operator<(const Signal& rhs) const
    {   
        return name != rhs.name ? name < rhs.name :
               moduleName != rhs.moduleName ? moduleName < rhs.moduleName :
               type != rhs.type ? type < rhs.type :
               lindex != rhs.lindex ? lindex < rhs.lindex :
               rindex < rhs.rindex;
    }
    std::string toSygusName()
    {
        return name;
    }
    int getWidth()
    {
        return lindex - rindex + 1;
    }
};

#endif // UTILS_H